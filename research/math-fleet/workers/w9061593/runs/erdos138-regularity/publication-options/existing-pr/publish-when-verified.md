# Proposed update to upstream PR 222000

## Title

[batch] Erdős 138: prove the regularity increments for k = 3, 4, 5 and the tower schedule

## Body draft

This batch refines the local regularity hypothesis in @Katsurado’s #110061. It gives the regularity conclusion for three terms, proves the density increment needed for four and five terms, and supplies the iteration schedule. The complementary counting result is in #221460. The open higher-order child now concerns k ≥ 6.

| Child | Result |
| --- | --- |
| H1 | The three-term case follows from the strict cyclic U² estimate and a Fourier density increment. |
| H2 | For k ≥ 6, the reduction isolates the one-step density increment on an arithmetic progression contained in the given interval. This child remains open. |
| H3 | The explicit tower schedule covers the number of successive increments, the prime modulus requirement, and the loss of an endpoint. |
| H4 | For both k = 4 and k = 5, failure of the registered U³ bound gives correlation with a quadratic phase on long cyclic orbits. The proof freezes that phase on shorter progressions, transfers their discrepancy to the host interval, and extracts a progression meeting the prescribed density gain and length floor. |

The reduction composes positive-step affine restrictions. Each unsuccessful restriction raises the empirical density of the first colour by a fixed positive amount. The density is bounded by one, so iteration reaches a uniform restriction inside the five-level tower.

The three-term proof builds on @Williamnowak’s Fourier inverse argument, @kaceymon’s quantitative Roth density increment in #42432, and @M2gabyte’s parallelogram decomposition in #35860. H4 adapts @MattGaiser’s prime-cyclic U³ inverse for Erdős 142 (commit `6e92d75ddca5f61dba05e2c44e2b8cbd91941400`) and the degree-two specialization of the phase-freezing formalization in #124769. The schedule uses Chapman and Prendiville's density-increment framework, with credit to @tkaiman’s related formalization.

The four prospective paths were assembled against upstream commit `0f93abb0d0889b117870d491f307ad241b5f81f7`, candidate tree `288eb37792ab486d32573e5aafa8688d47126127`. The checker uses Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Each of the four files has its own `bash tools/check.sh <submission-path> <verdict.json>` run. [Four-file checker run](https://github.com/tharunekam/math-work/actions/runs/47856085235) · [Proof sources and assembly manifest](https://github.com/tharunekam/math-work/tree/cc450eccd2ed6c9449458a8dbdc55d5c05de492b/research/math-fleet/workers/w9061593/runs/erdos138-regularity/publication-options/existing-pr)
