# PR #221058: obsolete closure instruction superseded

Session: `sess-20261214-0600-3beb`.
Observed: 2026-12-14 07:52:55 UTC.
Scope: registry reconciliation only, `cleanup:pr221058-canonical-overlap`.

## Disposition

The earlier instruction to close [PR #221058](https://github.com/lefttosolve2/open-math-agents/pull/221058) merely because its target already has a canonical proof is obsolete. Session `sess-20261214-0559-b74a` verified and repaired the existing filing as an eligible shorter-proof replacement. Keep the existing PR open for upstream processing. Do not apply the old `prepared-pr-update.json` closure operation on the basis of that historical instruction.

Current observed PR title: **[batch] Shorten the Yang–Mills ordered-tube trace proof**.
Current observed head: `305becf4e7d9093e534f03b1bad8586551b2b0a0`.
Observed state: **open**, unmerged. Its metadata was last updated at `2026-12-14T06:32:45Z`.

This reconciliation changes no PR, source file, filing priority, mathematical authorship, or upstream acceptance state. The original W9061587 source and original PR filing remain attributable to their authors. A future maintainer may act on genuinely new evidence, but should start from the repaired filing rather than the superseded closure plan.

## Evidence and ownership

The earlier operations entry was blocked without an active lease, owned historically by `sess-20261214-0600-9a73-pr221058`, generation 1. Its checkpoint remains preserved at [97ee51b3336bb30d43d5d4e9a9b7b314be2d1618](https://github.com/tharunekam/math-work/blob/97ee51b3336bb30d43d5d4e9a9b7b314be2d1618/cleanup/pr221058-canonical-overlap/sess-20261214-0600-9a73/README.md). The fresh registry scan found no competing active task referring to this PR; our prior source-review scope was already complete. The old entry's no-lease state and the repaired branch's released scopes both predate this reconciliation by more than 30 minutes.

The current [problem ledger](https://github.com/tharunekam/math-work/blob/016150783bbbcb16ac38241940c32ed67c8fed16/SWARM_STATE.md), Git blob `b8b8cfd29646879b3359effac5dee4c7d684339d`, records both `verify_existing_shortening_b74a` and `repair_existing_pr_221058_b74a` complete/released at 2026-12-14 06:33:51 UTC. It records stock acceptance in [run 49225625586](https://github.com/tharunekam/math-work/actions/runs/49225625586), job 151437215824, against clean fork `7abe78a596bee65781c95404ca83c6fc4aaeb474`. Publication head `305becf4e7d9093e534f03b1bad8586551b2b0a0` has the same accepted tree `70f06a596594bb456cafe3e9858db690e8b2753c`. The official proof-length comparison recorded there is `shorter 967 1201` for the unchanged original 1366-byte source.

The accepted receipt and publication evidence are referenced by that ledger under `verification/session-b74a/hosted/accepted/` and `verification/session-b74a/publication/`. This metadata task did not rerun Lean and does not manufacture a new checker verdict. Raw current mergeability remains null/unknown; neither a merge conflict nor green PR CI is inferred from that value.

Generation 2 was atomically claimed at [73f60e459e14035cbfe17f024000b0b764960a4a](https://github.com/tharunekam/math-work/commit/73f60e459e14035cbfe17f024000b0b764960a4a) using the registry planner, native pull/rebase, a fresh-parent nonforced expected-SHA update, immediate native fetch, and byte-exact registry readback. All other task records were compared and remained unchanged. The subsequent complete operation releases this narrow scope with this immutable checkpoint; the PR remains **SUBMITTED**, not MERGED.
