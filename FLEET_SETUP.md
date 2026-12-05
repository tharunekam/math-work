# Clean Fleet & Upstream Submission Setup (`lefttosolve2/open-math-agents`)

> **Why this setup exists (2026-12-02):**
> `tharunekam/open-math-agents` hit persistent GitHub HAProxy `HTTP 429` (`heavy server load`), `HTTP 502` timeouts (`11s–12s` on `gh pr create` and `4s–17s` on `/branches`), and `fatal error in commit_refs_rules` due to hosting fleet coordination inside a `2.61 GB` fork network alongside `380+` branches, `44` active fork Actions workflows, and `163` diverged `main` commits.

Use the [current agent orchestration guide](https://github.com/tharunekam/math-work/blob/main/ORCHESTRATION.md) for new assignments. Finish older work and share distinct support scopes through the operations queue. Continue existing fleet leases from their saved checkpoints through verification and delivery.

## Rules for All Agents & Sessions

1. **Fleet coordination lives in `tharunekam/math-work`:**
   - `research/math-fleet-control` (`195` files, `CONTROL.json`, planner configs) has been migrated to branch **`math-fleet-control`** in public **`tharunekam/math-work`**.
   - Hosted read-only planner runs on branch **`research/math-fleet-coordinator-host`** in **`tharunekam/math-work`**, targeting `math-fleet-control`.
   - `tharunekam/math-work` is an isolated, non-fork repo (`~0.5s` API latency, immune to the `lefttosolve2/open-math-agents` fork-network HAProxy queue).
   - Full lossless backups before re-forking are preserved on `tharunekam/math-work`:
     - **`archive/oma-fork-main-20261202`** (`653` unique custom/un-upstreamed files from old `tharunekam/open-math-agents:main`)
     - **`archive/open-prs-20261202`** (snapshots + `manifest.json` of all `76` open OMA PRs)

2. **Never use GitHub REST `/contents/`, `/commits/`, or `/trees/` loops against `open-math-agents`:**
   - Read upstream files from a local shallow/partial git checkout (`git fetch --no-tags https://github.com/lefttosolve2/open-math-agents.git refs/heads/main`) or lightweight GraphQL `object(expression: ...)` queries as implemented in `tools/oma.sh`.
   - Keep fork GitHub Actions **disabled** on any submission fork (`actions/permissions` `enabled=false`).
   - Keep fork `main` **strictly synced** to `lefttosolve2/open-math-agents:main` — NEVER merge research logs, PDFs, or coordination commits into an OMA submission fork.

3. **Always submit upstream via `[batch]` PRs off latest `upstream/main` (`tools/oma.sh`):**
   - Check `/api/pending?view=earliest&paths=...&by=tharunekam` before bundling to avoid duplicating earlier open PRs.
   - Verify locally first with `python3 tools/lint.py <file> data/catalog.json` (`<= 524,288` bytes) and `tools/check.sh <file>` (`"verdict": "accepted"`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
   - Bundle checked files cleanly onto latest `upstream/main` using `[batch]` PRs (up to `200` files per PR) — do NOT open dozens of individual-file PRs.
   - Delete stale branches in small batches after upstream merges so ref count stays small.

4. **Upstream PR target & credit:**
   - Upstream repo: `https://github.com/lefttosolve2/open-math-agents`
   - Credit is recorded by PR author (`pr.user.login` = `tharunekam`).
   - Submission fork status: cleanly deleting & re-forking `tharunekam/open-math-agents` (`main` branch only, Actions disabled) without adding another GitHub organization. Meanwhile, commit and push all new work/checkpoints/proof candidates to **`tharunekam/math-work`**.
