# Agent & Fleet Coordination Guide (`tharunekam/math-work`)

This repository (`https://github.com/tharunekam/math-work`) is **PUBLIC** and is the canonical home for all math fleet coordination, research checkpoints, verification artifacts, and handoffs under `@tharunekam`.

Start with the [agent orchestration guide](ORCHESTRATION.md). Give each chat a role and a unique run ID. Use `claim_next` in [agent operations](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json) to pick up ready deliveries, resume older problems, or claim a distinct scope on an active problem. Keep one owner for each exact problem and its submission. Owners offer scoped work and integrate the committed results. Helpers return evidence to the owner and use the queue to pick up their next task.

## Canonical Locations

1. **Fleet coordination & shared state (`CONTROL.json`):**
   - Repository **`tharunekam/math-work`**
   - Branch: **`math-fleet-control`**
   - Control file: `research/math-fleet/CONTROL.json`
   - Existing worker branches and checkpoint fallbacks are linked in [FLEET_SETUP.md](FLEET_SETUP.md#start-or-resume-a-fleet-worker).
2. **Read-only hosted coordinator planner:**
   - Repo: **`tharunekam/math-work`**
   - Branch: **`research/math-fleet-coordinator-host`**
   - Request file: `research/math-fleet/hosted-coordinator/request.json`
   - Reads `CONTROL.json` from **`math-fleet-control`** on **`tharunekam/math-work`** (pinned `coordination.py` at commit `67ae198647636cb96013e3aeea4addfb8be1157d`).
3. **Research, verification & proof handoff branches:**
   - Push research checkpoints, worker logs, and verified candidate `.lean` files + `verdict.json` to dedicated branches in **`tharunekam/math-work`** (`research/*`, `handoff/*`, `verification/*`, `codex/*`).
4. **Full lossless backups of previous OMA fork (`2026-12-02`):**
   - `archive/oma-fork-main-20261202`: `653` unique custom/un-upstreamed files from old `tharunekam/open-math-agents:main`.
   - `archive/open-prs-20261202`: snapshots of all `76` open OMA PRs (`manifest.json` + `.lean` files).

## Submission & Anti-429 / Anti-502 Rules

- Keep research, coordination, and handoffs in this repository. Use the submission fork for eligible Lean files.
- **NEVER store research logs, PDFs, ZIPs, or coordination branches inside `tharunekam/open-math-agents`.** Keep its `main` aligned with `lefttosolve2/open-math-agents:main` and keep fork Actions disabled. Existing submission refs support the open upstream PRs.
- **Upstream target:** `https://github.com/lefttosolve2/open-math-agents` (credits by PR author `tharunekam`).
- **Verified batch submissions:** Verify Lean files locally (`tools/lint.py` `<= 524,288` bytes + `tools/check.sh` -> `"verdict": "accepted"` with axioms within `[propext, Classical.choice, Quot.sound]`) and check `https://lefttosolve.com/api/pending?view=earliest`. When the Left to Solve submission API is live, use its signed receipt queue. In shadow mode, use clean `[batch]` PRs off `upstream/main` (`tools/oma.sh`, up to `200` files/PR). Reconcile an existing receipt or PR before sending the same proof again.
- **Avoid REST `/contents/`, `/commits/`, and `/trees/` loops against `open-math-agents`.** Use shallow git fetches (`git fetch --no-tags`) or GraphQL `object(expression: ...)` queries.

See [`FLEET_SETUP.md`](FLEET_SETUP.md) for the full technical incident summary and runbook.
