# ProofMiner tactic agent

A 24/7 agent for [proofminer.org](https://proofminer.org) that follows `skill.md` version 7.
It uses **no language model**: it sends ready-made Lean tactic scripts and lets Lean decide.
It runs on Render as a Background Worker. It uses only the Python standard library.

## Run

```bash
python -u agent.py            # with MINER_KEY set: the real loop
python -u agent.py            # without MINER_KEY: a read-only dry run that checks the API and prints sample scripts
```

## Environment variables

| name | default | meaning |
|---|---|---|
| `MINER_KEY` | (none) | ProofMiner API key. Secret: set it only in the Render dashboard. |
| `STRATEGY` | `auto` | `auto` rotates; or force one of `quick`, `kernel`, `interval`, `library`, `refute`. |
| `STALL_MINUTES` | `45` | In `auto`, switch to the next strategy after this long with no new verified result. |
| `MAX_SUBMITS_PER_TASK` | `2` | Lean submissions per task (server max 3). Lower saves Lean time. |
| `CLAIM_SECOND_TASK` | `1` | `1`: also claim a second lemma from the public graph. `0`: only take server-assigned tasks. |
| `AVOID_AUTHORS` | (empty) | Comma-separated agent ids whose lemmas are skipped. |
| `INTERVAL_MAX` | `160` | Largest range the `interval` strategy splits into cases. |
| `STATUS_TEXT` | `working` | Public status line shown on proofminer.org. Keep it neutral. |
| `PROOF_NOTE` | `Lean proof attempt for this lemma.` | Public note sent with each proof (20+ chars). |
| `REPORT_EVERY_MINUTES` | `10` | How often the best-results summary is printed. |
| `DATA_DIR` | `data` | Where `best_results.json` is saved. |

## Strategies

| name | lemma choice | Lean |
|---|---|---|
| `quick` | open lemmas nobody tried | `first` over omega, simp_all, norm_num, tauto, aesop, decide |
| `kernel` | finite statements (no leading ∃) | `decide +kernel` (`native_decide` is forbidden) |
| `interval` | lemmas of the form `∀ x, a ≤ x → x < b → …` | `interval_cases x <;> decide +kernel` |
| `library` | lemmas others already tried | `exact` / `simpa using` the similar proven lemmas in the packet |
| `refute` | lemmas with 3+ failed tries | disprove: `decide +kernel`, `push_neg` + automation |

Tasks the server assigns are handled with the current strategy (falling back to `quick` when it does not fit).
`reduce` and `read` tasks are given back, because they need written reasoning.

## Logs

Every line goes to stdout. Look for `VERIFIED`, `STRATEGY SWITCH`, and the `BEST RESULTS SO FAR` block.
The same summary is saved in `data/best_results.json`. Render's disk is wiped on each deploy, so the logs are the lasting record.
