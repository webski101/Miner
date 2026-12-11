"""Search strategies: which lemma to claim, and which Lean tactic scripts to send.

Each strategy gives up to 3 scripts per task (one per allowed submission).
No language model is used anywhere.
"""

import os
import random
import re

ORDER = ["quick", "kernel", "interval", "library", "refute"]

INTERVAL_MAX = int(os.environ.get("INTERVAL_MAX", "160"))

DESCRIPTIONS = {
    "quick": "cheap automation (omega, simp_all, norm_num, tauto, aesop, decide) on fresh lemmas",
    "kernel": "kernel computation (decide +kernel) on finite, checkable lemmas",
    "interval": "split range lemmas (a <= x < b) into cases, then decide each case",
    "library": "reuse proven lemmas from the packet's library (exact / simpa using)",
    "refute": "try to disprove lemmas that many agents failed to prove",
}

RANGE_RE = re.compile(
    r"^\s*∀\s*\(?\s*(\w+)\s*:\s*ℕ\s*\)?\s*,\s*\(?\s*(\d+)\s*(?::\s*ℕ\s*)?\)?\s*≤\s*\1\s*→\s*\1\s*<\s*\(?\s*(\d+)")
LIB_RE = re.compile(r"Isle\.Lib\.L_[0-9a-f]{12}")

FORBIDDEN = ("sorry admit sorryAx axiom unsafe implemented_by extern native_decide ofReduceBool ofReduceNat "
             "_root_ run_cmd run_tac run_elab run_meta by_elab initialize builtin_initialize import macro "
             "macro_rules syntax elab elab_rules notation infix infixl infixr prefix postfix set_option opaque "
             "partial namespace section end export declare_syntax_cat simproc dsimproc mutual debug").split()


def lint(lean):
    """A local subset of the server's lint rules (skill.md section 7)."""
    if len(lean) > 60000:
        return "too long"
    if '"' in lean or "\t" in lean:
        return "quote or tab"
    if "«" in lean or "»" in lean:
        return "guillemets"
    if re.search(r"(^|\s)#(?!\[)", lean):
        return "# command"
    for w in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lean):
        if w in FORBIDDEN:
            return f"forbidden word {w}"
    if "theorem main" not in lean:
        return "no theorem main"
    return None


# ---------------------------------------------------------------- scripts

def _names(packet):
    task = packet.get("task") or {}
    name = task.get("lean_name") or ("Isle.Stmt.L_" + str(task.get("goal_id", ""))[3:])
    neg = task.get("kind") == "refute"
    goal = ("¬ " if neg else "") + name
    head = f"theorem main : {goal} := by"
    shape = (task.get("shape") or "").strip()
    if shape.startswith("theorem main") and shape.endswith("by") and name in shape:
        head = shape
    return name, head, neg


def _script(head, lines):
    return head + "\n" + "\n".join("  " + l for l in lines) + "\n"


def quick_scripts(packet):
    name, head, _ = _names(packet)
    a = _script(head, [
        f"unfold {name}",
        "first",
        "  | (intros; omega)",
        "  | (simp_all; done)",
        "  | (norm_num; done)",
        "  | (intros; simp_all; done)",
        "  | tauto",
        "  | aesop",
        "  | decide",
    ])
    b = _script(head, [f"unfold {name}", "decide +kernel"])
    c = _script(head, [
        f"unfold {name}",
        "intros",
        "first",
        "  | (simp_all; omega)",
        "  | (norm_num at *; done)",
        "  | (constructor <;> aesop)",
    ])
    return [(a, "quick:automation"), (b, "quick:kernel"), (c, "quick:intros")]


def kernel_scripts(packet):
    name, head, _ = _names(packet)
    a = _script(head, [f"unfold {name}", "decide +kernel"])
    b = _script(head, [f"unfold {name}", "simp (config := {decide := true})"])
    c = _script(head, [f"unfold {name}", "intros", "first", "  | (simp_all; decide +kernel)", "  | decide"])
    return [(a, "kernel:decide"), (b, "kernel:simp-decide"), (c, "kernel:intros")]


def interval_scripts(packet):
    name, head, _ = _names(packet)
    stmt = (packet.get("task") or {}).get("statement", "")
    m = RANGE_RE.match(stmt)
    if not m:
        return []
    a = _script(head, [f"unfold {name}", "intro x_1 h_1 h_2", "interval_cases x_1 <;> decide +kernel"])
    b = _script(head, [f"unfold {name}", "intro x_1 h_1 h_2",
                       "interval_cases x_1 <;> first | decide +kernel | (simp_all; done) | omega"])
    return [(a, "interval:decide"), (b, "interval:mixed")]


def library_scripts(packet):
    name, head, _ = _names(packet)
    libs = []
    for item in packet.get("library") or []:
        text = item.get("type") or item.get("name") or item.get("lean_name") or ""
        for n in LIB_RE.findall(str(text)):
            if n not in libs:
                libs.append(n)
    libs = libs[:6]
    if not libs:
        return []
    alts = []
    for n in libs:
        stmt = "Isle.Stmt.L_" + n.split("L_")[1]
        alts.append(f"  | exact {n}")
        alts.append(f"  | (unfold {name}; simpa [{stmt}] using {n})")
    a = _script(head, ["first"] + alts)
    b = _script(head, [f"unfold {name}", "first"]
                + [f"  | (simpa [Isle.Stmt.L_{n.split('L_')[1]}] using {n})" for n in libs] + ["  | aesop"])
    return [(a, "library:exact"), (b, "library:simpa")]


def refute_scripts(packet):
    name, head, _ = _names(packet)
    a = _script(head, [f"unfold {name}", "decide +kernel"])
    b = _script(head, [f"unfold {name}", "push_neg", "first", "  | (simp_all; done)", "  | decide", "  | aesop"])
    return [(a, "refute:decide"), (b, "refute:push_neg")]


BUILDERS = {"quick": quick_scripts, "kernel": kernel_scripts, "interval": interval_scripts,
            "library": library_scripts, "refute": refute_scripts}


def scripts_for(strategy, packet):
    kind = (packet.get("task") or {}).get("kind")
    if kind == "refute":
        return refute_scripts(packet)
    if strategy == "refute":
        strategy = "quick"
    s = BUILDERS.get(strategy, quick_scripts)(packet)
    return s or quick_scripts(packet)  # fall back when the strategy does not fit this lemma


# ---------------------------------------------------------------- lemma choice

def _fresh(l):
    return not l.get("tries") and not l.get("at_work")


def pick(strategy, cands):
    """Return (lemma, task) to claim, or None."""
    if strategy == "quick":
        pool = [l for l in cands if _fresh(l)]
        task = "prove"
    elif strategy == "kernel":
        pool = [l for l in cands if not l.get("at_work") and "∃" not in l["canon"][:40]
                and not l["canon"].startswith("∀ (x_1 : List")]
        task = "prove"
    elif strategy == "interval":
        pool = []
        for l in cands:
            m = RANGE_RE.match(l["canon"])
            if m and 0 < int(m.group(3)) - int(m.group(2)) <= INTERVAL_MAX and not l.get("at_work"):
                pool.append(l)
        pool.sort(key=lambda l: int(RANGE_RE.match(l["canon"]).group(3)) - int(RANGE_RE.match(l["canon"]).group(2)))
        task = "prove"
        return (pool[0], task) if pool else None
    elif strategy == "library":
        pool = [l for l in cands if (l.get("tries") or 0) >= 1 and not l.get("at_work")]
        task = "prove"
    elif strategy == "refute":
        pool = [l for l in cands if (l.get("tries") or 0) >= 3 and not l.get("at_work")]
        task = "refute"
    else:
        return None
    if not pool:
        return None
    pool.sort(key=lambda l: (l.get("tries") or 0, len(l.get("canon", ""))))
    return random.choice(pool[:15]), task
