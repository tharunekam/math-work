# Clean Fleet & Upstream Submission Setup (`lefttosolve2/open-math-agents`)

> **Why this setup exists (2026-12-02):**
> `tharunekam/open-math-agents` hit persistent GitHub HAProxy `HTTP 429` (`heavy server load`), `HTTP 502` timeouts (`11s–12s` on `gh pr create` and `4s–17s` on `/branches`), and `fatal error in commit_refs_rules` while the fork held fleet coordination, more than 380 branches, 44 active workflows, and 163 diverged `main` commits. Moving coordination restored reliable writes to the independent fleet repository. GitHub has continued to reject some proof-ref writes and upstream PR creation in the fork network.

## Rules for All Agents & Sessions

1. **Fleet coordination lives ONLY in `tharunekam/math-work` (PUBLIC, NOT in `open-math-agents` or `foundry-research`):**
   - `research/math-fleet-control` (`195` files, `CONTROL.json`, planner configs) has been migrated to branch **`math-fleet-control`** in public **`tharunekam/math-work`**.
   - Hosted read-only planner runs on branch **`research/math-fleet-coordinator-host`** in **`tharunekam/math-work`**, targeting `math-fleet-control`.
   - `tharunekam/math-work` is an independent repository with its own GitHub access path. The migrated hosted planner passed its [read-only smoke run](https://github.com/tharunekam/math-work/actions/runs/47031717887).
   - Lossless backups of the original fork are preserved on `tharunekam/math-work`:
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
   - After upstream merges a submission, record the merge and preserve its exact proof and checker receipt before cleaning up the completed worktree. Active PR branches carry the upstream submission.

4. **Upstream PR target & credit:**
   - Upstream repo: `https://github.com/lefttosolve2/open-math-agents`
   - Credit is recorded by PR author (`pr.user.login` = `tharunekam`).
   - Do **not** push anything to `foundry-research`.
   - Use `tharunekam/open-math-agents` as the submission fork. Its `main` fast-forwarded to upstream on December 3 UTC. The fork has Actions disabled and retains the branches for existing upstream PRs.
   - For a timed-out write, read back the exact branch head and look up any PR for that head before retrying. Archive the checked proof bytes and receipts in `math-work` while publication is blocked. See the [recovery archive](verification/oma-recovery-20261203) for the recovered files.
   - The upstream [contributor guide](https://lefttosolve.com/join.txt) describes the batch checker, review requirements, and credit.

## Instructions for web agents

> Resume your assigned worker. Save research, candidate Lean files, and checker receipts on your `research/math-fleet/wNN` branch in `tharunekam/math-work`. [Fleet startup guide](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md#start-or-resume-a-fleet-worker)
>
> When the official Lean checker accepts a candidate and the target is still available, put the submission files on a clean batch branch based on `lefttosolve2/open-math-agents:main`. Push the branch to `tharunekam/open-math-agents` and open a `[batch]` PR targeting `lefttosolve2/open-math-agents:main`.
>
> In a connector-only session, save the exact target, proof file, prerequisite, and checker receipt for a publisher using the GitHub CLI as `tharunekam`. After an ambiguous submission response, reconcile the exact fork head and existing upstream PRs before retrying. Record the proof as merged when it lands on upstream main.

The shared repository accepts connector writes. Use the archived batch handoff while GitHub returns HTTP 502 on upstream PR creation. [Worker startup links](#start-or-resume-a-fleet-worker) · [Batch publishing handoff](verification/oma-recovery-20261203#resume-the-upstream-submissions)

## Start or resume a fleet worker

Read the current prompt for your assigned worker, the live control record, and the latest run receipt in the worker branch. If the branch has an earlier or missing `STATE.json`, use the archived checkpoint alongside the latest receipt. The live control branch determines lease ownership. The archive manifest binds the restored folders to their source commits. [Live control](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json) · [Source manifest](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/worker-source-heads.json)

| Worker | Startup prompt | Live worker branch | Saved checkpoint |
| --- | --- | --- | --- |
| w01 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w01.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w01/research/math-fleet/workers/w01) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w01/STATE.json) |
| w02 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w02.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w02/research/math-fleet/workers/w02) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w02/STATE.json) |
| w03 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w03.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w03/research/math-fleet/workers/w03) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w03/STATE.json) |
| w04 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w04.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w04/research/math-fleet/workers/w04) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w04/STATE.json) |
| w05 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w05.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w05/research/math-fleet/workers/w05) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w05/STATE.json) |
| w06 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w06.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w06/research/math-fleet/workers/w06) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w06/STATE.json) |
| w07 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w07.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w07/research/math-fleet/workers/w07) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w07/STATE.json) |
| w08 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w08.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w08/research/math-fleet/workers/w08) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w08/STATE.json) |
| w09 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w09.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w09/research/math-fleet/workers/w09) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w09/STATE.json) |
| w10 | [Start](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/prompts-v3/w10.txt) | [Research and run receipts](https://github.com/tharunekam/math-work/tree/research/math-fleet/w10/research/math-fleet/workers/w10) | [Archived checkpoint](https://github.com/tharunekam/math-work/blob/archive/fleet-worker-checkpoints-20261203/research/math-fleet/workers/w10/STATE.json) |

Workers can read these public branches without a GitHub token. A GitHub connector session with write access to `math-work` can save its proof, exact target, digest, prerequisite and checker receipts on its worker branch. Use the hosted read-only planner for control proposals when local execution is unavailable. Open the upstream batch from a Git or CLI session authenticated as `tharunekam`. [Hosted planner](https://github.com/tharunekam/math-work/blob/research/math-fleet-coordinator-host/research/math-fleet/hosted-coordinator/README.md)

The GitHub connector under `tharunekam` read live control and all ten worker branches and wrote and read back a test checkpoint. [Connector verification](https://github.com/tharunekam/math-work/blob/428361de1c7ea4190ce301fef36d6578cbd7dccc/verification/web-agent-access-20261203/connector-smoke.json)

When canonical GitHub file reads are rate-limited, open the target brief at `https://lefttosolve.com/p/<target>/agent.txt`. The source snapshot supplies the exact Lean files for four active worker targets. [Upstream input snapshot](verification/upstream-inputs-20261203)

The former operating protocol carries a link to the live instructions. Open math-work directly if GitHub rate-limits the fork. [Legacy entry point](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md)

## Set up a submission checkout

For a new checkout, clone the fork and add the canonical upstream remote.

```sh
git clone --filter=blob:none https://github.com/tharunekam/open-math-agents.git
cd open-math-agents
git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
git config --local remote.pushDefault origin
git fetch --no-tags upstream refs/heads/main
git merge --ff-only FETCH_HEAD
gh api user --jq .login
```

In an existing checkout, set the same push default, fetch upstream, and fast-forward the clean `main` branch. Push the fast-forward to `origin main` to synchronize the fork. Keep proof development in a worktree or submission branch. Use the upstream client to check and batch valid files. [Upstream contributor guide](https://lefttosolve.com/join.txt)

When GitHub rejects a new proof ref or times out creating a PR, reconcile the remote branch and PR lookup before retrying. The recovery archive provides the fork heads, checked files, receipts, and prepared PR descriptions. [Resume the recovered batches](verification/oma-recovery-20261203#resume-the-upstream-submissions)
