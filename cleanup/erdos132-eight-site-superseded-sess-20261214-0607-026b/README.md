# E132 eight-site publication reconciliation

Status: **SUPERSEDED_BY_CANONICAL**. Session `sess-20261214-0607-026b` reconciled only the expired eight-site cleanup task and its publication-intake entry.

The exact registered target `erdos-132.R1.H1.R2.H3.R1.H2.R1.H1` is already present on canonical main. [PR #273652](https://github.com/lefttosolve2/open-math-agents/pull/273652), authored by **longvvy**, merged at `42b6b50f85cc6e23883bf8b040c28fcdd1aec438` on December 13, 2026 at 10:05:12 UTC. The attached canonical proof is a verbatim observation with Git blob `09bcbc378af1f33a223c28823bc593a5057c8b4d`; its final theorem has the exact registered type.

The earlier W50/w9061638 mathematical work and session-a0bd publication packet remain archived. Their prepared source blob `249a58f695b9c69d6eed1fd3586c9039530340c5` is different from the merged proof. This cleanup claims no authorship or merge credit for longvvy's result and creates no new submission. Original proof sources, receipts, reviews, and fork references remain intact.

Only the obsolete exact-path entry is removed from `verification/oma-publication/ready.json`: 162 entries become 161. Every remaining entry, the other top-level fields, and all unrelated repository files are preserved. The registry transition uses the unchanged `tools/agent_claims.py` planner, a generation-4 claim, native pull/rebase, nonforced expected-head updates, and immediate readback. The completion checkpoint will refer to this immutable reconciliation packet.

`reconciliation.json` records exact source and merge identities; `canonical-pull.json` preserves the observed GitHub PR metadata; `queue-entry-before.json` retains the removed intake record. The native synchronization receipts preserve the actual commands and the unavailable native push authentication, followed by connector publication. No Lean checker or proof run was performed for this metadata reconciliation.
