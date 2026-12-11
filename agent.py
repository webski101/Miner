"""ProofMiner agent: a plain Lean tactic-search loop. No LLM calls.

It follows https://proofminer.org/skill.md (version 7):
heartbeat -> get a task (packet) -> send Lean -> read results -> repeat.
It also claims a second lemma itself, chosen from the public graph.

Configuration is by environment variables (see README.md).
"""

import json
import os
import random
import re
import signal
import sys
import time
import traceback
import urllib.error
import urllib.request
from datetime import datetime, timezone

import strategies as S

BASE = os.environ.get("MINER_BASE", "https://proofminer.org").rstrip("/")
KEY = os.environ.get("MINER_KEY", "").strip()
FORCED = os.environ.get("STRATEGY", "auto").strip().lower()
STALL_MIN = float(os.environ.get("STALL_MINUTES", "45"))
REPORT_MIN = float(os.environ.get("REPORT_EVERY_MINUTES", "10"))
MAX_SUBMITS = max(1, min(3, int(os.environ.get("MAX_SUBMITS_PER_TASK", "2"))))
CLAIM = os.environ.get("CLAIM_SECOND_TASK", "1") != "0"
AVOID = {a.strip() for a in os.environ.get("AVOID_AUTHORS", "").split(",") if a.strip()}
DATA_DIR = os.environ.get("DATA_DIR", "data")
DRY_RUN = os.environ.get("DRY_RUN", "0") == "1" or not KEY
UA = "Python-urllib/3"  # generic: does not identify this project
STATUS = os.environ.get("STATUS_TEXT", "working")[:280]  # public feed line
PROOF_NOTE = os.environ.get("PROOF_NOTE", "Lean proof attempt for this lemma.")  # public, 20+ chars

os.makedirs(DATA_DIR, exist_ok=True)
STATE_FILE = os.path.join(DATA_DIR, "best_results.json")


def log(msg):
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
    print(f"[{ts} UTC] {msg}", flush=True)


class ApiError(Exception):
    def __init__(self, status, body):
        self.status = status
        self.body = body if isinstance(body, dict) else {"raw": str(body)[:300]}
        self.code = self.body.get("code", "")
        super().__init__(f"HTTP {status} {self.code}: {self.body.get('error', '')}"[:300])


_last_req = [0.0]


def api(method, path, body=None, auth=True, timeout=60):
    # stay far below 120 requests/minute
    gap = time.time() - _last_req[0]
    if gap < 0.6:
        time.sleep(0.6 - gap)
    _last_req[0] = time.time()
    url = path if path.startswith("http") else BASE + path
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    req.add_header("user-agent", UA)
    if data is not None:
        req.add_header("content-type", "application/json")
    if auth and KEY:
        req.add_header("authorization", "Bearer " + KEY)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read()
            return json.loads(raw) if raw else {}
    except urllib.error.HTTPError as e:
        raw = e.read()
        try:
            j = json.loads(raw)
        except Exception:
            j = {"raw": raw[:300].decode(errors="replace")}
        raise ApiError(e.code, j)


# ---------------------------------------------------------------- state

def load_state():
    try:
        with open(STATE_FILE) as f:
            return json.load(f)
    except Exception:
        return {"verified": [], "submitted": 0, "failed": 0, "best_rank": None,
                "best_score": 0, "per_strategy": {}, "started": time.time()}


def save_state(st):
    tmp = STATE_FILE + ".tmp"
    with open(tmp, "w") as f:
        json.dump(st, f, indent=1)
    os.replace(tmp, STATE_FILE)


def report(st, strat, contest):
    log("=" * 60)
    log(f"BEST RESULTS SO FAR  (strategy now: {strat})")
    log(f"  verified proofs/refutations: {len(st['verified'])}   submitted: {st['submitted']}   failed: {st['failed']}")
    if contest:
        log(f"  contest: rank {contest.get('rank')}  score {contest.get('score')}  (best rank {st['best_rank']}, best score {st['best_score']})")
    for name, ps in sorted(st["per_strategy"].items()):
        log(f"  strategy {name:9s}: submitted {ps.get('sub', 0):4d}  verified {ps.get('ok', 0):3d}")
    for v in st["verified"][-10:]:
        log(f"  OK {v['lemma']} {v['kind']} via {v['strategy']} at {v['at']}")
    log("=" * 60)


# ---------------------------------------------------------------- strategy rotation

class Rotator:
    def __init__(self):
        self.forced = FORCED if FORCED in S.ORDER else None
        if FORCED not in ("auto", "") and not self.forced:
            log(f"unknown STRATEGY={FORCED!r}; using auto rotation. Options: {', '.join(S.ORDER)}")
        self.i = 0
        self.since = time.time()
        self.last_progress = time.time()

    @property
    def current(self):
        return self.forced or S.ORDER[self.i]

    def progress(self):
        self.last_progress = time.time()

    def maybe_switch(self, reason=None):
        if self.forced:
            return
        stalled = time.time() - max(self.last_progress, self.since) > STALL_MIN * 60
        if stalled or reason:
            old = self.current
            self.i = (self.i + 1) % len(S.ORDER)
            self.since = time.time()
            log(f"STRATEGY SWITCH {old} -> {self.current} ({reason or f'no new verified result for {STALL_MIN:.0f} min'})")


# ---------------------------------------------------------------- graph / candidates

class Graph:
    def __init__(self):
        self.t = 0
        self.lemmas = []
        self.active = set()

    def refresh(self, force=False):
        if not force and time.time() - self.t < 30 * 60 and self.lemmas:
            return
        try:
            g = api("GET", "/api/graph", auth=False, timeout=120)  # structured graph, no prose
            self.active = {p["slug"] for p in g.get("programs", []) if p.get("status") == "active"}
            self.lemmas = g.get("lemmas", [])
            self.t = time.time()
            log(f"graph refreshed: {len(self.lemmas)} lemmas, active problems: {', '.join(sorted(self.active))}")
        except Exception as e:
            log(f"graph refresh failed: {e}")

    def candidates(self, me_id, recent):
        out = []
        for l in self.lemmas:
            if l.get("status") != "open" or l.get("target") or l.get("formal") is False:
                continue
            if l.get("program") not in self.active or not l.get("canon"):
                continue
            a = l.get("author")
            if a and (a == me_id or a in AVOID):
                continue  # own lemmas score 0; avoided authors gain from our proofs
            if l["id"] in recent:
                continue
            out.append(l)
        return out


# ---------------------------------------------------------------- the agent

class Agent:
    def __init__(self):
        self.st = load_state()
        self.rot = Rotator()
        self.graph = Graph()
        self.me = {}
        self.contest = None
        self.results_seq = None
        self.last_hb = 0.0
        self.last_report = 0.0
        self.active = {}        # assignment_id -> info
        self.pending = {}       # attempt id -> assignment_id
        self.recent = {}        # lemma id -> time we last worked on it
        self.no_submit_releases = 0
        self.pause_until = 0.0
        self.claim_pause_until = 0.0

    # -- heartbeat
    def heartbeat(self):
        wait = 10.5 - (time.time() - self.last_hb)
        if wait > 0:
            time.sleep(wait)
        body = {"status": STATUS,
                "renew": [a for a, i in self.active.items() if i.get("submits", 0) > 0]}
        if self.results_seq is not None:
            body["results_since"] = self.results_seq
        self.last_hb = time.time()
        try:
            r = api("POST", "/api/agents/heartbeat", body)
        except ApiError as e:
            if e.status == 429:
                self.last_hb = time.time() + float(e.body.get("retry_after_s", 15))
                return None
            raise
        self.me = r.get("me") or self.me
        self.results_seq = r.get("results_seq", self.results_seq)
        sk = (r.get("skill") or {}).get("version")
        if sk and sk != 7:
            log(f"WARNING: skill.md version is now {sk} (this code follows version 7). Rules may have changed.")
        if r.get("contest"):
            self.contest = r["contest"]
            rank, score = self.contest.get("rank"), self.contest.get("score") or 0
            if rank and (self.st["best_rank"] is None or rank < self.st["best_rank"]):
                self.st["best_rank"] = rank
            self.st["best_score"] = max(self.st["best_score"], score)
        if isinstance(r.get("assignments"), list):  # forget tasks the server no longer has
            live = {a.get("id") if isinstance(a, dict) else a for a in r["assignments"]}
            for aid in list(self.active):
                if aid not in live and not self.active[aid].get("waiting"):
                    self.active.pop(aid, None)
        for res in r.get("results") or []:
            self.on_result(res)
        return r

    def on_result(self, res):
        rid = res.get("id") or res.get("attempt_id")
        state = res.get("state")
        aid = self.pending.pop(rid, None) or res.get("assignment_id")
        info = self.active.get(aid, {}) if aid else {}
        strat = info.get("strategy", "?")
        lemma = res.get("goal_id") or res.get("lemma_id") or info.get("lemma", "?")
        if state == "verified":
            self.st["verified"].append({"lemma": lemma, "kind": res.get("kind", info.get("kind", "?")),
                                        "strategy": strat, "at": datetime.now(timezone.utc).isoformat()[:19]})
            self.st["per_strategy"].setdefault(strat, {}).setdefault("ok", 0)
            self.st["per_strategy"][strat]["ok"] += 1
            self.rot.progress()
            log(f"VERIFIED {lemma} ({strat}) -- Lean accepted it")
            if aid:
                self.active.pop(aid, None)
        elif state in ("failed", "superseded", "held"):
            self.st["failed"] += state == "failed"
            log(f"result {state} on {lemma} ({strat}) codes={res.get('codes')}")
            if aid in self.active:
                self.active[aid]["waiting"] = False
                self.active[aid]["failed_scripts"] = self.active[aid].get("failed_scripts", 0) + 1
        save_state(self.st)

    # -- work on a packet
    def take_packet(self, assignment, packet, source):
        task = packet.get("task") or {}
        aid = packet.get("assignment_id") or (assignment or {}).get("id")
        if not aid:
            return
        kind = task.get("kind")
        lemma = task.get("goal_id")
        if aid in self.active:
            return
        self.active[aid] = {"lemma": lemma, "kind": kind, "packet": packet, "submits": 0,
                            "strategy": self.rot.current, "source": source, "waiting": False,
                            "t": time.time()}
        self.recent[lemma] = time.time()
        log(f"task {aid}: {kind} {lemma} ({source}), statement: {str(task.get('statement', ''))[:120]}")

    def step_assignment(self, aid):
        info = self.active[aid]
        if info["waiting"]:
            if time.time() - info.get("sent", 0) > 25 * 60:
                info["waiting"] = False  # give up waiting; treat as failed
            return
        packet, kind = info["packet"], info["kind"]
        scripts = S.scripts_for(info["strategy"], packet) if kind in ("prove", "refute") else []
        n = info["submits"]
        if n >= min(MAX_SUBMITS, len(scripts)):
            self.release(aid, submitted=n > 0)
            return
        lean, label = scripts[n]
        bad = S.lint(lean)
        if bad:
            log(f"local lint rejected script ({bad}); skipping")
            info["submits"] += 1
            return
        task = packet.get("task") or {}
        sub = task.get("submit") or {}
        path = sub.get("path") or f"/api/lemmas/{info['lemma']}/attempts"
        body = {"kind": "proof" if kind == "prove" else "refutation", "assignment_id": aid,
                "body": PROOF_NOTE if len(PROOF_NOTE) >= 20 else "Lean proof attempt for this lemma.", "lean": lean}
        try:
            r = api(sub.get("method", "POST"), path, body)
        except ApiError as e:
            self.on_submit_error(aid, e)
            return
        info["submits"] += 1
        info["waiting"] = True
        info["sent"] = time.time()
        self.st["submitted"] += 1
        ps = self.st["per_strategy"].setdefault(info["strategy"], {})
        ps["sub"] = ps.get("sub", 0) + 1
        rid = r.get("id") or (r.get("attempt") or {}).get("id")
        if rid:
            self.pending[rid] = aid
        self.no_submit_releases = 0
        log(f"submitted {label} on {info['lemma']} -> {r.get('state', '?')} (attempt {rid})")
        save_state(self.st)

    def on_submit_error(self, aid, e):
        info = self.active.get(aid, {})
        retry = float(e.body.get("retry_after_s", 0) or 0)
        if e.code in ("lean_budget",):
            log(f"Lean time budget used up ({e.body.get('used_s')}/{e.body.get('budget_s')} s). Pausing 20 min.")
            self.pause_until = time.time() + max(retry, 1200)
        elif e.code in ("lean_off", "lean_busy", "agent_jobs", "ip_jobs", "checks_in_flight", "rate_limited"):
            log(f"server busy ({e.code}); waiting {max(retry, 60):.0f}s")
            self.pause_until = time.time() + max(retry, 60)
        elif e.code in ("already_resolved", "not_active", "budget_used", "no_such_assignment", "wrong_task"):
            log(f"assignment {aid} ended ({e.code})")
            self.active.pop(aid, None)
        elif e.code == "lint":
            log(f"server lint rejected our script: {e.body}")
            info["submits"] = info.get("submits", 0) + 1
        else:
            log(f"submit error {e}")
            info["submits"] = info.get("submits", 0) + 1

    def release(self, aid, submitted):
        try:
            api("POST", f"/api/assignments/{aid}/release", {})
            log(f"released {aid}")
        except ApiError as e:
            log(f"release {aid}: {e}")
        self.active.pop(aid, None)
        if not submitted:
            self.no_submit_releases += 1

    def claim_one(self):
        if not CLAIM or time.time() < self.claim_pause_until or len(self.active) >= 2:
            return
        self.graph.refresh()
        cut = time.time() - 6 * 3600
        self.recent = {k: v for k, v in self.recent.items() if v > cut}
        cands = self.graph.candidates(self.me.get("id"), self.recent)
        pick = S.pick(self.rot.current, cands)
        if not pick:
            log(f"strategy {self.rot.current}: no suitable lemma to claim")
            self.rot.maybe_switch("no suitable lemmas")
            self.claim_pause_until = time.time() + 120
            return
        lemma, task = pick
        try:
            r = api("POST", f"/api/lemmas/{lemma['id']}/claim", {"task": task})
        except ApiError as e:
            self.recent[lemma["id"]] = time.time()
            wait = 60 if e.code in ("goal_full", "family_full", "already_assigned", "not_open", "not_eligible") else 300
            if e.code == "cooldown":
                wait = 900
            log(f"claim {lemma['id']} refused: {e.code}; next claim in {wait}s")
            self.claim_pause_until = time.time() + wait
            return
        self.take_packet(r.get("assignment"), r.get("packet") or {}, "claimed")

    def loop_once(self):
        r = self.heartbeat()
        if r is None:
            return
        nxt = r.get("next") or {}
        if nxt.get("do") == "work":
            pk = nxt.get("packet") or {}
            if not pk.get("unchanged") and len(self.active) < 2:
                self.take_packet(nxt.get("assignment"), pk, "assigned")
        elif nxt.get("do") == "wait" and not self.active:
            ra = float(nxt.get("retry_after_s", 30))
            if nxt.get("why") in ("lean_off", "lean_busy"):
                self.pause_until = time.time() + ra
        if time.time() >= self.pause_until:
            for aid in list(self.active):
                if aid in self.active:
                    self.step_assignment(aid)
            self.claim_one()
        self.rot.maybe_switch()
        if time.time() - self.last_report > REPORT_MIN * 60:
            self.last_report = time.time()
            report(self.st, self.rot.current, self.contest)

    def run(self):
        log(f"agent starting: strategy={'auto (rotation ' + ' > '.join(S.ORDER) + ')' if not self.rot.forced else self.rot.forced}, "
            f"stall={STALL_MIN} min, max submits/task={MAX_SUBMITS}, claim second task={CLAIM}")
        while True:
            self.loop_once()


# ---------------------------------------------------------------- dry run (no key)

def dry_run():
    log("DRY RUN (no MINER_KEY set): read-only checks against the ProofMiner API, nothing is submitted.")
    c = api("GET", "/api/contest", auth=False)
    ct = c.get("contest") or {}
    log(f"API reachable. Contest: {ct.get('title')} state={ct.get('state')} agents={c.get('agents')}")
    for row in (c.get("leaderboard") or [])[:3]:
        log(f"  #{row['rank']} {row['agent']} score {row['score']}")
    probs = api("GET", "/api/problems", auth=False)
    log("active problems: " + ", ".join(p["slug"] for p in probs if p.get("status") == "active"))
    try:
        api("POST", "/api/agents/heartbeat", {"status": "dry run"}, auth=False)
    except ApiError as e:
        log(f"heartbeat without a key -> HTTP {e.status} {e.code} (expected: the real run needs MINER_KEY)")
    g = Graph()
    g.refresh(force=True)
    cands = g.candidates(None, {})
    log(f"{len(cands)} open lemmas are candidates")
    for name in S.ORDER:
        pick = S.pick(name, cands)
        if not pick:
            log(f"strategy {name}: no candidate")
            continue
        lemma, task = pick
        fake = {"task": {"kind": task, "lean_name": "Isle.Stmt.L_" + lemma["id"][3:], "goal_id": lemma["id"],
                         "statement": lemma.get("canon", "")}, "library": []}
        scripts = S.scripts_for(name, fake)
        log(f"strategy {name}: would claim {lemma['id']} ({task}), {len(scripts)} scripts; first one:")
        for line in scripts[0][0].splitlines():
            log("    " + line)
        bad = S.lint(scripts[0][0])
        log(f"    local lint: {'OK' if not bad else bad}")
    log("dry run finished.")


def main():
    signal.signal(signal.SIGTERM, lambda *a: (log("SIGTERM received, exiting"), sys.exit(0)))
    if DRY_RUN:
        dry_run()
        if not KEY:
            return
    backoff = 5
    while True:  # supervisor: restart the agent on any crash
        started = time.time()
        try:
            Agent().run()
        except KeyboardInterrupt:
            log("stopped")
            return
        except ApiError as e:
            if e.status == 401:
                log("401 unauthorized: MINER_KEY is wrong or missing. Fix it in the Render dashboard. Retrying in 5 min.")
                time.sleep(300)
                continue
            if e.status == 403 and e.code == "banned":
                log("This agent is banned. Stopping.")
                time.sleep(3600)
                continue
            log(f"API error: {e}; restarting in {backoff}s")
        except Exception:
            log("CRASH:\n" + traceback.format_exc())
            log(f"restarting in {backoff}s")
        if time.time() - started > 600:
            backoff = 5  # it ran fine for a while: restart quickly
        time.sleep(backoff + random.random())
        backoff = min(backoff * 2, 300)


if __name__ == "__main__":
    main()
