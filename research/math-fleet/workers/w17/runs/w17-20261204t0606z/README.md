# w17: sparse halves on the 16-vertex Vega graph

**IN_PROGRESS · NOT_READY · one `sorry` · no upstream PR.** [Problem statement](https://lefttosolve.com/p/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1) · [worker proof](proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.lean) · [machine-readable state](../../STATE.json) · [research history](RESEARCH.md).

This is a reduction leaf of Erdős 128. The worker file imports the canonical upstream reduction and retains its exact `OMA.solution` type. The only missing proof is the statement `MathFleetCanonicalVega.RemainingCutInterior`. It concerns light, mixed weights outside the checked degree, heavy-vertex, pentagon, independent-fill, and two-shore cases. Only a proof of this entire residual, checked without placeholders against upstream, would qualify for publication.

## Checked in Lean

| Result | Scope | Evidence |
| --- | --- | --- |
| Weighted-degree bound | A normalized weighting with every degree at most 13601/40000 has an ordinary sparse half. | [kernel](https://github.com/tharunekam/math-work/actions/runs/47297294457) |
| Induced pentagon | If e is the mass on vertices with at most one cycle neighbor and τ the mass of extra twins, 13e+6τ≤2/5 suffices. A different construction handles literal five-cycles with all five weights ≥9/50 and outside ≤1/20. | [incidence](https://github.com/tharunekam/math-work/actions/runs/47300029257) · [literal](https://github.com/tharunekam/math-work/actions/runs/47303153755) |
| Three explicit masks | A mixed region has three candidate masks and a verified region retaining only five upper coordinate bounds. | [initial](https://github.com/tharunekam/math-work/actions/runs/47304145345) · [expanded](https://github.com/tharunekam/math-work/actions/runs/47305031505) |
| Heavy vertex and independent base | Under the independent-mass ceiling 2/5, any vertex of mass ≥1/5 suffices. An independent base of mass a with an anticomplete filler of mass t suffices if t(a−1/10)≥1/25. | [heavy vertex](https://github.com/tharunekam/math-work/actions/runs/47306961143) · [general base](https://github.com/tharunekam/math-work/actions/runs/47308540716) |
| Weighted Mantel fill | On any finite triangle-free graph, if an independent base of mass in [11/50,1/2] has enough disjoint anticomplete filler to reach 1/2, a feasible mask has ordered energy ≤49/1250. | [kernel and axioms](https://github.com/tharunekam/math-work/actions/runs/47312158940) |
| Paired cuts | Two disjoint shores each of mass ≤1/2 and with their respective cut costs both ≤2/25 give a balanced mask with paired cost ≤2/25. Its cheaper half meets the ordinary target. | [kernel and axioms](https://github.com/tharunekam/math-work/actions/runs/47313530581) |
| Combined theorem | `RemainingCutInterior → H1`. The standalone proof with no placeholders has SHA-256 `50d3a47bbf67817549e0e1a582c86f8dde6e62534c67e9ba6c7a318c3f78e293`. | [assembled check](https://github.com/tharunekam/math-work/actions/runs/47314731056) |

## Upstream type and toolchain

[Canonical import check 47314731072](https://github.com/tharunekam/math-work/actions/runs/47314731072) rebuilt the five reduction modules at upstream `529fbfdbd966eab353351dff4b5483a85d9623ca` and checked `RemainingCutInterior → _root_.OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1`. Both the canonical build and final conditional Lean invocation exited zero with empty stderr. The exact worker source at [8933ed1b](https://github.com/tharunekam/math-work/commit/8933ed1b78b9bc6c6e21d0e9941d850b9fcb45b4) has SHA-256 `be13e7aab1e6800bdf92884d4acb1c4d5328291c288708399767cea392888cec`. The harness supplied the remaining mathematical obligation explicitly as a premise. Earlier [check 47308540714](https://github.com/tharunekam/math-work/actions/runs/47308540714) verified the predecessor `RemainingMixed → H1`.

The checked environment uses Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each kernel result audited its declared theorem axioms; the only dependencies reported are `propext`, `Classical.choice`, and `Quot.sound`. The [receipts](verification/receipts) preserve the commands, exit codes, source identities and actual compiler output, including linter messages. No official unconditional checker receipt exists.

On the last read of upstream main at `529fbfdbd966eab353351dff4b5483a85d9623ca`, the five canonical reduction blobs were unchanged, the exact target proof path returned 404, and the exact-ID PR search found no matches.

## Exact research results outside Lean

- [Degree certificates](experiments/decision/degree_cover): under the additional linear hypotheses, all 295 profiles for maximum degree ≤0.341 have an independent integer Farkas/RUP replay. An exact solver checked 2,038 profiles for degree ≤0.342; a Lean replay of these stronger bounds remains open.
- [Boundary classification](experiments/decision/equality_boundary.md): at independence mass 2/5, the equality supports are the 1,311 labeled balanced complete C5 blow-ups. This and the [cycle deletion work](experiments) leave a strict interior to prove.
- [62,014-profile search](experiments/decision/degree_cover/union): 16 finite searches yielded 62,014 distinct valid capacity profiles. An exact rational point escapes all of them; it also admits 4,752 genuine sparse masks. The expanded linear projection still has an escaping point that admits 4,048 sparse masks.
- [Paired-cut evidence](experiments/decision/paired_cuts): 354 inclusion-maximal disjoint independent pairs suffice for the independent-shore test and handle two uncovered points. A common portfolio of half choices for all C5 endpoints fails; the explicit positive point outside their convex hull itself has numerous sparse halves. A five-coordinate local optimum can also have excessive energy while a six-coordinate change produces a sparse pair.
- [Moment relaxations](experiments/decision/GLOBAL_MOMENT_OBSTRUCTION.md): a rational non-product moment matrix satisfied all applicable mask inequalities of a linear relaxation. The associated true weight vector has a sparse half. [Additional PSD constraints](experiments/decision/PSD_INTERIOR_NEIGHBORHOOD.md) reject that relaxation witness.

## Bounded continuation

[Real-product search 47314832607](https://github.com/tharunekam/math-work/actions/runs/47314832607) completed a finite separation procedure on the actual 16 real weights, split by a vertex attaining maximum weighted degree. An independent exact replay reproduced all 29 rational models, their feasible mask counts, their minima and all previous mask constraints. There are 54 distinct mask implications; 22 models were already handled by the heavy-vertex lemma. No solver stage reported UNSAT. Four cases hit hard process timeouts: base case 4 and interior cases 2, 9 and 15. Their last checkpoints are incomplete, not solver decisions.

[Receipt archiver 47315616906](https://github.com/tharunekam/math-work/actions/runs/47315616906) succeeded and pushed [31 preserved stages](experiments/decision/nra/receipts/47314832607/INDEX.json) at commit `e9f3cf05898d2a203a7ecff36fab3222e43c823d`. [Independent replay](experiments/decision/nra/replay-20261204T1835Z) confirms the useful outputs without accepting a partial SAT relaxation as a counterexample. Both jobs are now finished.

The earlier fleet PRs #177886, #179310 and #179759 were open at their last recorded audit. No duplicate PR, empty progress commit, or upstream merge has been created for this target.
