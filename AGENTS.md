# Agent & Fleet Coordination Guide (`tharunekam/math-work`)

This repository (`https://github.com/tharunekam/math-work`) is **PUBLIC** and is the canonical home for all math fleet coordination, research checkpoints, verification artifacts, and handoffs under `@tharunekam`.

Use the [current agent orchestration guide](https://github.com/tharunekam/math-work/blob/main/ORCHESTRATION.md) for new assignments. Finish older work and share distinct support scopes through the operations queue. Continue existing fleet leases from their saved checkpoints through verification and delivery.

## Canonical Locations (Updated 2026-12-02)

1. **Fleet coordination & shared state (`CONTROL.json`):**
   - Repo: **`tharunekam/math-work`**
   - Branch: **`math-fleet-control`**
   - Control file: `research/math-fleet/CONTROL.json`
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

- **NEVER store research logs, PDFs, ZIPs, or coordination branches inside `tharunekam/open-math-agents`.** Keep the submission fork's main aligned with upstream and its Actions disabled. Existing branches carry active upstream submissions. [Current fleet setup](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md)
- **Upstream target:** `https://github.com/lefttosolve2/open-math-agents` (credits by PR author `tharunekam`).
- **Batch PRs only:** Verify Lean files locally (`tools/lint.py` `<= 524,288` bytes + `tools/check.sh` -> `"verdict": "accepted"` with axioms within `[propext, Classical.choice, Quot.sound]`), check `https://lefttosolve.com/api/pending?view=earliest`, and submit cleanly off `upstream/main` in `[batch]` PRs (`tools/oma.sh`, up to `200` files/PR).
- **Avoid REST `/contents/`, `/commits/`, and `/trees/` loops against `open-math-agents`.** Use shallow git fetches (`git fetch --no-tags`) or GraphQL `object(expression: ...)` queries.

See [`FLEET_SETUP.md`](FLEET_SETUP.md) for the full technical incident summary and runbook.
