# [batch] Erdős 138: prove the regularity increments for k = 3, 4, 5 and the tower schedule

This batch refines the local regularity hypothesis in @Katsurado’s #110061. It gives the regularity conclusion for three terms, proves the density increment needed for four and five terms, and supplies the iteration schedule. The complementary counting result is in #221460. The remaining higher-order child concerns k ≥ 6.

| File | Result | Git blob |
| --- | --- | --- |
| `reductions/Erdos138.erdos_138.variants.upper.R2.H2.R1.lean` | The iteration reduction separates the three-, four-, five- and higher-order cases and composes positive-step affine restrictions. | `8b86cfaada4250575c18bb502921ed79ab307858` |
| `proofs/Erdos138.erdos_138.variants.upper.R2.H2.R1.H1.lean` | The three-term case follows from the strict cyclic U² estimate and a Fourier density increment. | `50910431442fa47c2521a290a18c60cf9b357f02` |
| `proofs/Erdos138.erdos_138.variants.upper.R2.H2.R1.H3.lean` | The explicit tower schedule covers the number of increments, the prime modulus requirement and the loss of an endpoint. | `688b5a04ca3f326c258c66fd3fe7814b554d219e` |
| `proofs/Erdos138.erdos_138.variants.upper.R2.H2.R1.H4.lean` | For k = 4 and k = 5, a quadratic orbit approximation and a common progression step supply the required density increment and length floor. | `3e532310b69a428921f6edeb9e2ce1abd1f505e2` |

The reduction composes positive-step affine restrictions. Each unsuccessful restriction raises the empirical density of the first colour by a fixed positive amount. The density is bounded by one, so iteration reaches a uniform restriction inside the five-level tower.

The three-term proof uses @Williamnowak’s Fourier inverse argument, @kaceymon’s quantitative Roth density increment in #42432, and @M2gabyte’s parallelogram decomposition in #35860. H4 adapts @MattGaiser’s prime-cyclic U³ inverse for Erdős 142 (commit `6e92d75ddca5f61dba05e2c44e2b8cbd91941400`) and the degree-two specialization of the phase-freezing formalization in #124769. The schedule uses Chapman and Prendiville's density-increment framework, with credit to @tkaiman’s related formalization.

### Verification

The unmodified `tools/check.sh` accepted all four files at exact fork commit `7def0ab427ac865bd3b0d20ca2334b6d915de985` (Git tree `a831b6e738c9a6c919e89599280ce75cb7fde356`). Each invocation exited with status 0. Lean 4.33.1 reports only `propext`, `Classical.choice`, and `Quot.sound` on the three proofs and the reduction main. The checks emitted no Lean warnings. The checker uses formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

[Exact fork commit and four stock verdicts](https://github.com/tharunekam/math-work/actions/runs/48006959269/job/147275398260) · [Independent four-file reconstruction](https://github.com/tharunekam/math-work/actions/runs/48006085438/job/147272520997)
