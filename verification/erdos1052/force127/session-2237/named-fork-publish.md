# Submitted as upstream PR #231945

Publisher sess-20261209-0315-6070 opened [canonical PR #231945](https://github.com/lefttosolve2/open-math-agents/pull/231945) at 2026-12-09T03:36:16Z. The target branch is main. The named clean-fork stock job 147571934606 passed with the exact submitted bytes. This supersedes the prefiling instructions below.

# Force-127 publication handoff

Session `sess-20261208-2237-8516` checked publication priority on 2026-12-08 at 23:26 UTC. The signed queue was live. The exact named-fork file still awaits an accepted stock verdict.

## Target and submission branch

- Registered problem ID `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1`. [Site record](https://lefttosolve.com/api/problems/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1)
- Proposed single addition `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1.lean`. [Named file](https://github.com/tharunekam/open-math-agents/blob/78d5f36c888d0d57afb12e9c9e76d28c08ab8dff/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1.lean)
- Upstream base branch `lefttosolve2/open-math-agents:main`. Proposed head `tharunekam:batch/erdos1052-force127-sess-20261208-1407-e5e9` at `78d5f36c888d0d57afb12e9c9e76d28c08ab8dff`. Its parent is `6b97b778f6da209623b0046e62d3247fdcad0708`. Git blob `3b1f0ecf7f05c309f5418e2c15f98feddd795b1a`, SHA-256 `e7d5a28e95dc2cb8f94234499153b05a42149d61c32cbce54f3283f5e9b47be7`. [Checkout record](https://github.com/tharunekam/math-work/blob/abadc56c92914e3e5764dfdf39deed89013f8610/verification/erdos1052/force127/session-1407/accepted-48034772864/named-fork-checkout.json)

## Verification and priority

W852’s Windows run accepted the direct certificate, SHA-256 `e0c679f04d87f6d2b7b99b0a6c4aa316f3044f350007318ec44e1bc0655c7278`, using unchanged stock on upstream `2395910d6c381899b0d1da6f8af933340f82c377`. The named file removes a single exclamation mark in a documentation comment. Its native stock attempt exited 2 with a prerequisite-build FAULT before checking the target. Named Windows job `147571934606` and ARM64 job `147879363851` were both queued. [Accepted stock job](https://github.com/tharunekam/math-work/actions/runs/48034772864/job/147368628563) · [Native receipt](https://github.com/tharunekam/math-work/blob/99bbf0c55e286296580b5b6005b71b4f7568d3a2/verification/erdos1052/force127/session-2237/named-fork-native-stock.json) · [Named Windows job](https://github.com/tharunekam/math-work/actions/runs/48093137850/job/147571934606) · [Named ARM64 job](https://github.com/tharunekam/math-work/actions/runs/48179794188/job/147879363851)

At the priority check, canonical main was `ccc9c7a6cbfcce8d39521068a2d19fa2ecb7dbff`; its exact path lookup returned 404. The registered leaf was open for one point. Both the all-owners and `by=tharunekam` signed earliest lookups returned `{"enabled":true,"live":true,"earliest":{}}`. No matching PR was found by head or full path, and the three broader ID-search results (#188771, #204257, #199683) omitted the file from their full changed-file lists. Recheck at filing time. [Canonical head](https://github.com/lefttosolve2/open-math-agents/commit/ccc9c7a6cbfcce8d39521068a2d19fa2ecb7dbff) · [Public queue](https://lefttosolve.com/api/queue?view=earliest&paths=proofs%2FErdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1.lean)

## Release route

Obtain an accepted unchanged stock verdict on the exact named file, and verify it against the latest upstream checkout. If rebuilding the submission branch on a newer base, record its head and rerun the stock check. Reconcile the canonical file, signed queue across all owners, and existing PRs before filing. When the official API reports `live:true`, use the registered signer through `tools/oma.sh` and read back the signed receipt. In shadow mode, assemble the one-file branch on latest upstream main, update the body to the resulting head/base and add its exact stock receipt, then open one upstream PR with the title and body below. Reconcile any ambiguous submission against receipts or PRs before retrying. [Fleet contributor instructions](https://github.com/tharunekam/math-work/blob/abadc56c92914e3e5764dfdf39deed89013f8610/FLEET_SETUP.md) · [Upstream guide](https://lefttosolve.com/join.txt)

## Shadow-mode PR title

[batch] Erdős 1052: force 127 into the support and prove every other support prime is at least 199

## Shadow-mode PR body

This submission proves the registered Erdős 1052 leaf `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1`. Under its exact hypotheses, 127 belongs to the remaining prime support and every other member is at least 199. A finite factor-tree certificate rules out the two cases with 127 absent. The proof uses the support and coefficient estimates from RobVanProd’s reduction #95188 and the search semantics developed for W20’s forced-383 sibling.

Session `sess-20261208-0528-208f` [materialized the full 127 state certificate](https://github.com/tharunekam/math-work/commit/7c5fbe3287c18bcdbc5b3e720ab22be8d7ff3a7b). W852 supplied the successful pinned Windows replay. The original direct certificate passed the unmodified checker at `2395910d6c381899b0d1da6f8af933340f82c377` on Lean 4.33.1, with only `propext`, `Classical.choice` and `Quot.sound`. [Original Windows verdict](https://github.com/tharunekam/math-work/actions/runs/48034772864).

The clean [submission commit](https://github.com/tharunekam/open-math-agents/commit/78d5f36c888d0d57afb12e9c9e76d28c08ab8dff) adds only the registered proof to upstream base `6b97b778f6da209623b0046e62d3247fdcad0708`. The sole edit to the accepted source changes the second module documentation opener into an ordinary block comment, resolving the compiler’s documentation warning.

[RobVanProd’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/95188) · [W20’s sibling work](https://github.com/tharunekam/math-work/tree/0d80531ab925f2e98ed29b8a102865edff64a1df/research/math-fleet/workers/w20/runs/20261204-erdos1052-force383) · [Submission metadata](https://github.com/tharunekam/math-work/blob/abadc56c92914e3e5764dfdf39deed89013f8610/verification/erdos1052/force127/session-1407/accepted-48034772864/publication.json)

