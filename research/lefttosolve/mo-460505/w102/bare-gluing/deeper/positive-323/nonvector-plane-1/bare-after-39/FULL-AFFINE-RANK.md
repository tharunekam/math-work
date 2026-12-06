# The marked plane of specimen 323 must span all seven affine dimensions

In the regular ternary translation model for specimen 323, let P be the marked 27-point plane in its canonical coordinates (fragment 2). Its nine compulsory points are

`0, 11, 243, 322, 416, 892, 901, 1781, 2022`.

The six independent vectors `11, 243, 322, 416, 892, 901` span the affine hull of these points. Write a label as the seven ternary digits `x0,…,x6`, least significant first. Their unique six-dimensional hyperplane is H given by `x1=x3`. The two nonzero annihilating functionals have labels 33 and 57. The set has 729 points. Consequently, if P had affine dimension at most six, every member would lie in H. Exhibiting one compatible seven-dimensional ambient realization still requires completing all of the signed geometry.

## Exhaustive finite reduction inside H

Under P⊆H the bare point-domain checks leave 250 optional points alongside the nine anchors. Testing compulsory pair closures and pruning incompatible pairs leaves 19,781 admissible pairs of optional points. The exact signed-pair search chooses the still-undetermined direction 314 first. The upper domain of its signed sum has 80 values. Seven already give a forced ambient obstruction and fifteen leave no possible signed next choice. The 58 other totals are covered by explicit finite decision trees.

A decision fixes a signed family on all three of its axes. Plane closure, the 27-point bound, the signed table on the original specimen, the aperiodicity of P, previously certified forbidden conjunctions, and incidence with the required translated fragments supply necessary conditions on its descendants. A pair of points already in P must have its third point in P, so branching over all permitted thirds of a chosen pair preserves every possible solution. The search records both the integer direction chosen and its full list of still permissible sums. An internally closed 27-point table would be a distinct terminal result requiring further ambient verification.

At the frozen data snapshot [cd3ba45033e2dd1b55aa11543c1384e4bb8654df](https://github.com/tharunekam/math-work/commit/cd3ba45033e2dd1b55aa11543c1384e4bb8654df), the 58 decision trees have **114,237** archived nodes. Independent traversal rebuilt every pending stack from its original D314 child, followed every hash link, and ended with **zero unfinished paths** and **zero complete internal tables**. In those trees 10,715 nodes branch, 4,520 report an empty next-sign domain, 58,898 have an ambient generation obstruction, 34,894 force an exterior point inside, 4,057 violate a translated-fragment constraint, and 1,153 have other signed or translate incompatibilities. The accepted alternatives exhaust the root domains recorded by the geometric search. This is a computational exclusion of P⊆H for this specimen, subject to the soundness of the recorded necessary geometric rules. It is not a Lean proof of the full registered existence statement.

[All 80 initial choices and verified tree coverage](https://github.com/tharunekam/math-work/commit/349eb96a19ace7dd4b3df6fbe9b9f61b28d37c56) · [first hosted completion wave](https://github.com/tharunekam/math-work/actions/runs/47588548329) · [last ten root totals](https://github.com/tharunekam/math-work/actions/runs/47626888699).

## Recomputing the geometric decisions

The separate geometric checker reconstructs the exact stage-specific signed context and calls the geometric branch evaluator at every saved node. At ambient-obstruction leaves it physically checks each recorded third point against that node’s signed direction map. For any proper closed subsystem it also checks every internal pair. It additionally tests that each returned branch’s alternatives agree with the saved alternatives. Four read-only lanes completed all 80 original totals. They recomputed 114,321 geometric decisions, including the initial choices, and 58,905 ambient-obstruction checks. The literal signed arithmetic verified 1,472,604 joins and all 21 pairs in the small closed subsystem. Every lane exited successfully. The checker gives each conditional projection its own materialized physical bitmap and compares shared translated-fragment points as sets.

[Corrected geometric replay source](https://github.com/tharunekam/math-work/commit/d49b565317804a000d06d54a20f30bbdc0acb0bb) · [successful hosted geometric recomputation](https://github.com/tharunekam/math-work/actions/runs/47691625986) · [four job receipts and exact commands](https://github.com/tharunekam/math-work/commit/148acb62e45d08434a56cf80ab9de63e1c30a54f).

The surviving R21 grid work already includes point 21, which has x1≠x3, so that branch remains live. A separate full ambient analysis takes the complementary hypothesis that canonical point 21 lies outside P. It starts with the nine required points only, the unconditioned 638,103 signed-cell bitmap and 673 potential sums at direction 41. Both investigations can run independently of the six-flat exclusion.

[Rank-seven R21 grid continuation](https://github.com/tharunekam/math-work/actions/runs/47661481937) · [673-choice complementary pencil](https://github.com/tharunekam/math-work/commit/1ae613f55dda7b9f9b4de19ba6398d32b10c5bc7).
