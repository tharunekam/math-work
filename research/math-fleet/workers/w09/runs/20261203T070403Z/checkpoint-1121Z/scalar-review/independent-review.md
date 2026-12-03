# Independent review of the one-exceptional specializations

**Conclusion.** The theorem `MO121687.Scalar.indexed_face_coeff_nonneg` proves both claimed coefficient inequalities over ℚ for every integer n ≥ 4. Its only hypothesis is 3 ≤ m, where n = m + 1. Its arbitrary exponent vector d : Fin 2 →₀ ℕ covers every monomial uᵃzᵇ. The two choices are x₀ = z+u with all other inputs z, and x₀ = z with all other inputs z+u.

**Match to the problem.** I compared `indexedExpression` to the formula in `intake/mo121687-current.json`. It sums xᵢⁿ over all n indices, divides by n, and raises the result to 2m = 2n−2. The second term multiplies n factors, each with a rational factor 1/2. Erasing i in each inner product omits exactly xᵢ. For a single P and m copies of Q, the excluded products are Qᵐ at the exceptional index and P Qᵐ⁻¹ at each ordinary index. This gives the displayed factors (P²ᵐ+Q²ᵐ)/2 once and (Q²ᵐ+P²Q²⁽ᵐ⁻¹⁾)/2 exactly m times. The Lean identity `indexed_single_coordinate` proves this reduction over every commutative ℚ-algebra.

**Recovery of every coefficient.** `MO121687.Scalar.oneExceptional_coeff_nonneg` proves both normalized univariate inequalities for all k from binomial sums and the stop-loss comparison. The rational-to-real embedding reflects order, so `rational_normalized_coeff` establishes both inequalities over ℚ. The bivariate expressions are homogeneous of D = (m+1)2m, and evaluating u = X, z = 1 gives exactly the normalized polynomials. Mathlib's `coeff_homogenize` identifies the coefficient at (a,b) with the coefficient at a when a+b = D, and with zero otherwise. Thus dehomogenization loses no coefficient information here. The companion `scalar_convex_order` correctly represents E[φ(Y)] ≤ E[φ(X)] for all convex real φ, with X = n Bin(2m,1/n) and Y = 2 Bin(m,1/2) + 2m Ber(1/2) and independent summands in Y.

**Compiler records.** I recomputed the four hashes below. Each matches both the corresponding successful standalone compiler receipt and the module record in `axiom-audit.json`.

| Module | Source SHA-256 | Compiler log SHA-256 |
| --- | --- | --- |
| ScalarBase | ef36f839d7dd92260b4c1bfb30a3ea7c53fa18b79a19462af91e2c79be51119a | 67dfb5cc41f758db679367c79ac710121f207a5a59f22f8d9eecd0801314c6ad |
| HomogeneousFaces | 80cedc78ee1a1a97938be4487f1535ab7feced463a17231884acc496b31fc399 | 4866e6f182b9c11d953f52c1ba8981904c948a42b0fe3f206161365c7b35d86a |

All 19 axiom reports (16+3) match their source directives and the audit data by declaration name. Each lists exactly `propext`, `Classical.choice`, and `Quot.sound`. Neither source contains a proof hole or a new axiom. The receipts record Lean 4.33.1 and exit code zero. The Mathlib and Formal Conjectures checkout HEADs match the recorded pins. This independent review used the existing compiler records without recompilation.

**Scope.** The formal conclusion uses exceptional index zero in both orientations. By symmetry the exceptional coordinate may mathematically be moved to the last index in the first orientation. In the cumulative variables these two cases correspond to retaining only the base increment and, respectively, the last or the second increment. The formal theorem does not state the permutation or general cumulative-substitution identities. The general coefficient conjecture with independent increments, other multiplicity splits, and n = 3 lie outside this result. This review is a local research check. No official root checker or publication was involved.
