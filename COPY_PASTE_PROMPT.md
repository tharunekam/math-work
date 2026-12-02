# Copy/paste prompt for the next execution agent

Copy the entire section below into the next agent on any device. All referenced instructions and the recoverable research archive are already committed to the private GitHub repository; no ChatGPT conversation history or manual artifact download is required. Authenticate to GitHub with an account authorized to read the private repository.

---

Take ownership of the continuation of the two existing mathematics research projects documented here:

https://github.com/tharunekam/math-work/tree/handoff/shallit-suranyi-20261202

Clone the branch into a persistent execution environment. Read HANDOFF_EXECUTION.md, NEXT_AGENT_PROMPT.md, FRONTIER_CHECKPOINT.md, COMPLETION_CHECKLIST.md, COMPLETION_LEDGER.json, and AGENTS.md in full.

Restore the embedded research bundle and validate its integrity. Follow the original-artifact recovery instructions and recover or reconstruct any genuinely missing formal proof sources with fresh verification.

Continue both projects in parallel under confirmed ownership:

1. Surányi matrix inequality: the mathematical disproof is complete. Recover the formally verified proof package, obtain legitimate canonical publication, and drive it through official verification and acceptance.
2. Shallit Hankel determinant problem: attack the remaining unrestricted mathematical proof gap or find an exact counterexample. Complete independent verification, Lean formalization, canonical submission, and legitimate prize adjudication.

Use the highest available reasoning effort and independent reviewers. Do not duplicate existing work, switch to unrelated problems, repeat exhausted computational searches, or confuse partial results with complete solutions.

Work through the entire completion ledger systematically. Commit every substantive milestone to math-work with proof sources, verification receipts, hashes, current status, and next actions.

Prioritize actual execution over status reports. Do not declare completion until the applicable mathematical, formal verification, publication, acceptance, and prize gates are genuinely satisfied.

## Fresh-device bootstrap

```bash
git clone --single-branch --branch handoff/shallit-suranyi-20261202 https://github.com/tharunekam/math-work.git
cd math-work
git rev-parse HEAD
python3 tools/verify_recovery.py --restore ../math-work-recovered
python3 research/suranyi/verify_archived_witness.py
python3 research/shallit/critical_border_oracle.py --self-test
```

Use Git and Python 3.9+ with sufficient disk space; install the actual pinned Lean toolchain and dependencies separately when formal work requires them. The embedded archive is `recovery/open-math-handoff.bundle` (765170 bytes, SHA-256 `0f0bf19f52d331b9b51f6f986af98d0e2c6edd5f0721fbc796043e3076f96c15`). The verified prior recovery commit is `d61cdc92cb8591a052549f93dd85cf6d58b40f26` with 73 tracked files and a 72-entry manifest. These bootstrap checks do not prove the open Shallit theorem or constitute fresh Lean or canonical acceptance.

## Required scope and evidence

- [HANDOFF_EXECUTION.md](HANDOFF_EXECUTION.md): current primary detailed handoff, with exact mathematics, dependencies, and work allocation.
- [NEXT_AGENT_PROMPT.md](NEXT_AGENT_PROMPT.md): comprehensive execution instructions, including original-artifact export and publication routing.
- [FRONTIER_CHECKPOINT.md](FRONTIER_CHECKPOINT.md): exact research frontier, completed methods, obstructions and known remaining gaps.
- [COMPLETION_CHECKLIST.md](COMPLETION_CHECKLIST.md) and [COMPLETION_LEDGER.json](COMPLETION_LEDGER.json): 31 evidence gates; update when new evidence is obtained.
- [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md): explicit missing-source inventory and original SHA-256 anchors.
- [STATUS.json](STATUS.json), [HANDOFF.md](HANDOFF.md), [EXECUTE_NEXT.md](EXECUTE_NEXT.md), [PRIZE_AND_ACCEPTANCE.md](PRIZE_AND_ACCEPTANCE.md), [AGENTS.md](AGENTS.md): historical status, recovery, coordination, and acceptance requirements.
- [Recovery audit](audit/recovery-reconciliation-20261202.json): prior independent recovery reconciliation, exact archive identifiers and bounded oracle test scope.

The branch contains all recovered material available to the archival session, not all original temporary-workspace bytes. The original 19-file frozen Surányi package (commit f555b9fef6b3149c18a547af40fcb446bf20dc3f) and 1208-file later Shallit checkpoint (commit e18c819428c480ecf0e5b8029b154f3253595bfc) were not recovered. Export from an authorized original object store with tools/export_original_checkpoint.py and tools/recover_suranyi_handoff.py; see the detailed handoff. If unavailable, obtain exclusive ownership and reconstruct with fresh verification, never inheriting old hashes or receipts. Do not spend repeated runs looking at the same unavailable paths.

The private archive is not a public mathematical submission or live ownership lease. Refresh current coordination through the authorized sole writer, honor the actual service submission limit and repository rules, obtain a fenced claim/readback, and avoid overlapping the live fleet. Do not submit an already solved problem as open, fabricate approvals, or claim external acceptance without the actual exact-head verdict and canonical merge. No unauthorized public posts or external emails. No prize has been awarded. The next agent must report actual verified outcomes and preserve the next checkpoint in GitHub, not merely in local scratch space.

---
