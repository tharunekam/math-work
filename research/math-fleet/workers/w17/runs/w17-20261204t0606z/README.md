# w17 — sparse halves on the 16-vertex Vega graph

**Status: IN_PROGRESS · one remaining `sorry` · no upstream PR · NOT_READY.** [Exact LeftToSolve leaf](https://lefttosolve.com/p/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1). This is a reduction of Erdős 128, not a solution of the full prize problem.

[Worker proof](proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.lean) · [worker state](../../STATE.json) · [research notes](RESEARCH.md) · [verification receipts](verification/receipts)

## What is proved in Lean

The worker proof imports the real upstream reduction. It establishes the canonical target conditional on the single explicitly defined predicate `MathFleetCanonicalVega.RemainingMixed`. The one unfinished line is confined to this remaining case, after all original hypotheses and proved exclusions have been introduced.

| Checked result | Meaning | Pinned run |
| --- | --- | --- |
| `degree340025_sparse_mask` | Any normalized nonnegative weighting with every weighted degree ≤13601/40000 has a feasible sparse mask. No independent-mass, core or balance hypothesis is needed for this result. | [47297294457](https://github.com/tharunekam/math-work/actions/runs/47297294457) |
| `near_cycle_sparse_mask` | For an induced five-cycle, let e be the weight with at most one cycle neighbor and τ the weight of nonliteral twins. The sufficient bound is 13e+6τ≤2/5. | [47300029257](https://github.com/tharunekam/math-work/actions/runs/47300029257) |
| `literal_cycle_sparse_mask` | The five literal cycle weights are each ≥9/50 and their complement has weight ≤1/20. | [47303153755](https://github.com/tharunekam/math-work/actions/runs/47303153755) |
| `three_mask_sparse`, `five_cap_sparse` | A mixed region has three explicit witnesses. Keeping five upper bounds (coordinates 10,12,13,14,15) with the specified lower vector suffices, using trimmed masks if needed. | [box](https://github.com/tharunekam/math-work/actions/runs/47304145345) · [enlargement](https://github.com/tharunekam/math-work/actions/runs/47305031505) |
| `one_fifth_vertex_mask`, `degree_weight_mask` | Any vertex of weight ≥1/5 suffices, improving 17/80. More generally a vertex of weight a and nonneighbor mass t (excluding itself) suffices if t(a−1/10)≥1/25. | [47306961143](https://github.com/tharunekam/math-work/actions/runs/47306961143) |
| `independent_base_mask`, `H1_of_mixed` | If an independent base of mass a has a disjoint set of mass t with no edges to the base and t(a−1/10)≥1/25, a sparse mask exists. The combined dispatcher proves `RemainingMixed → H1`. | [47308540716](https://github.com/tharunekam/math-work/actions/runs/47308540716) |
| `weighted_mantel`, `anticomplete_mask` | An independent base of mass at least 11/50 and at most 1/2, with sufficient disjoint anticomplete filler to make a half, gives ordered cost ≤49/1250. No independent-mass ceiling is needed. | [47312158940](https://github.com/tharunekam/math-work/actions/runs/47312158940) |

The pentagon and independent-base lemmas are formulated for arbitrary finite triangle-free graphs under their displayed independent-mass premises. The assembled result uses the literal Vega graph. The last standalone check used the byte-identical upstream H1 definition, exited zero with empty stderr, and reported only `propext`, `Classical.choice`, and `Quot.sound`. Its source SHA-256 is `b03693db15dff3b5eb371e13f0174f7b5dfb75410cbb845452ba6cbf21eb5537`. There are 309 distinct helper declarations across separate pinned checks; this is a declaration count, not a solved-problem count.

## Exact upstream type

[Run 47306131211](https://github.com/tharunekam/math-work/actions/runs/47306131211) built the five canonical reduction modules at upstream commit `1a7b35a0e59dee0180f66894ad88426baf98619e`, then verified `RemainingFiveCap → _root_.OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1`. Earlier [run 47303076438](https://github.com/tharunekam/math-work/actions/runs/47303076438) verified the three-region version. [Run 47308540714](https://github.com/tharunekam/math-work/actions/runs/47308540714) / job 144957817406 **passed** the actual-import test for the current source: `RemainingMixed → _root_.OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1`. The exact worker proof at `b171d7b8cf7389d36401c1cf31dd98319adc7c94` has SHA-256 `ac58347af618006d316a2998cc74decec733fa12d5b5914f05f6c926398497b1`. Canonical module build and conditional Lean command both exited zero with empty stderr; the final theorem reported the three approved axioms. None of these conditional checks is an official unconditional solution receipt.

Toolchain: Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The final canonical reduction blob is `31dd4132eb96201fd2c806d3fb891a0e2784cc86`. Receipts preserve exact commands, stdout including linter warnings, stderr, exit codes, source identities and audited axioms.

## What is still open

The remaining weights are not yet covered. A possible counterexample to the remaining implication would satisfy every original H1 premise, have a weighted degree above 13601/40000, have **every single weight below 1/5**, lie outside both certified pentagon cases and the five-cap region, and fail every independent-base sufficient inequality. No such counterexample is known, and there is no contradiction proof for all such weights.

## Exact external evidence, separate from kernel acceptance

- [Degree ≤341/1000](experiments/decision/degree_cover/README.md): a finite group-capacity cover for the admissible H1 domain. All 266 halves and 295 covers were checked; the regenerated rational linear query returned UNSAT. A separately checked integer proof with 2,845 arithmetic clauses and 851 propositional steps now certifies coverage without trusting the SMT solver. This uses additional H1 premises compared with the kernel degree bound above.
- [Equality at independent mass 2/5](experiments/decision/equality_boundary.md): an external argument and exact computations classify balanced complete five-cycle blowups as the equality cases at this boundary. There are 1,311 induced complete blowup supports. The finite map, coloring and interval receipts are archived. This does not settle the strict interior.
- [Global moment obstruction](experiments/decision/GLOBAL_MOMENT_OBSTRUCTION.md): a rational non-product matrix satisfies all 1,491 base conditions and every feasible mask inequality of a linear relaxation. [Centered-square certificate](experiments/decision/PSD_INTERIOR_NEIGHBORHOOD.md) excludes that mean and an L1 neighborhood using stronger inequalities. The actual weights already have [a sparse half on an L1 ball of radius 3/125](experiments/decision/anchor_l1_ball.md).
- [Cycle deletion and other experiments](experiments): analytical and exact integer certificates for further regions, plus reproducible counterexamples to restricted proof strategies. These are not official acceptance.

Keep the claim on w17. Do not publish this worker file with the remaining placeholder. The three earlier audited fleet PRs were still open at unchanged heads when last refreshed; no duplicate PR or merge was created. [Bounded residual search](https://github.com/tharunekam/math-work/actions/runs/47310093631) finished all 16 maximum-degree cases. The [combined bank and replay](experiments/decision/degree_cover/union) contain 62,014 distinct witnesses; the exact rational model misses the bank, but has 4,752 sparse masks and 3,328 violations of the paired obstruction. No case was fully covered. No recurring or indefinite agent is installed.

External exact checks also establish the subcase with every weighted degree at most 0.342 under the linear hypotheses, using 2,038 capacity profiles. This extends the external 0.341 result. Neither replaces the unconditional Lean goal.

[Additional projection](experiments/decision/degree_cover/union/augmented_result.json): combining 62,014 certificates, all disjoint independent Mantel guards, three cap profiles, the external degree bound and C5 deletion tests still leaves a rational point. The exact point itself has 4,048 sparse masks and does not satisfy the paired obstruction. [An explicit two-cut argument](experiments/decision/degree_cover/union/paired_ball.md) rules out the paired obstruction throughout an L1 ball of radius 7/80 about the previous model.
