# Exact cyclotomic coefficient bridge

Project: `tharunekam/open-math-agents` only.

Status: ordinary mathematical derivation complete; Lean source and three literal type guards authored. **The new bridge has not yet been accepted by the pinned Lean runtime.** No full-target, nonnegativity, or novelty claim is made.

## Exact statement

Let

\[
F_d(X)=\begin{cases}1-X&d=1,\\\Phi_d(X)&d\ne1,\end{cases}
\qquad
\nu_d(e)=\begin{cases}\mu(d/e)&e\mid d,\\0&e\nmid d.\end{cases}
\]

Write the coefficient table as

\[
c_z(j)=\begin{cases}
1&j=0,\\
1&j>0,\ z=-1,\\
-1&j=1,\ z=1,\\
0&\text{otherwise}.
\end{cases}
\]

Thus for the only exponents used, \(z\in\{-1,0,1\}\), this is the table for \((1-T)^z\). Define the finite polynomial

\[
P_{n,e,z}(X)=\sum_{j=0}^{n}c_z(j)X^{ej},
\qquad
G_{n,d}(X)=\prod_{e=1}^{n}P_{n,e,\nu_d(e)}(X).
\]

The strongest endpoint states

\[
d>0,\quad 0\le k\le n
\quad\Longrightarrow\quad
[X^k]F_d=[X^k]G_{n,d}.
\]

The source indexes the product by `i : Fin n`, with part size `i + 1`, and the sum by `j : Fin (n + 1)`. These are exactly the index types and weights used by the finite coefficient grid and weighted parity endpoint.

For \(n\ge2\), the same formula holds with the ordinary cyclotomic polynomial \(\Phi_d\), because \(F_1=-\Phi_1\) and both have zero coefficient in every degree at least two. For a prime \(q>n\) with \(q\nmid d\), it gives the literal pair identity

\[
[X^n](\Phi_d+\Phi_{dq})=
[X^n]\left(
\prod_{e=1}^n P_{n,e,\nu_d(e)}+
\prod_{e=1}^n P_{n,e,-\nu_d(e)}
\right).
\]

There is no hypothesis asserting any of these identities. They are derived from the explicit cyclotomic and Möbius definitions and the preceding unit/factor lemmas.

## Proof chain and edge cases

1. The normalized-unit module gives the exact identity in integral formal power series
   \[
   F_d=\prod_{e\mid d}(1-X^e)^{\mu(d/e)}\qquad(d>0).
   \]
   All positive-index bases are actual units of `PowerSeries ℤ`, built using `invOfUnit`; the negative powers are therefore well-defined without changing coefficient rings. The normalized divisor product \(\prod_{e\mid d}F_e=1-X^d\) was proved before applying Mathlib's multiplicative Möbius inversion.

2. For every positive divisor \(e\) of \(d\), Möbius takes one of the three values \(-1,0,1\). The preceding single-factor theorem identifies each coefficient through degree \(n\) with \(P_{n,e,\mu(d/e)}\). Agreement through a fixed degree is preserved by a finite product, using the coefficient convolution formula.

3. If \(e>n\), then \(P_{n,e,z}\) has the same coefficients through degree \(n\) as the constant polynomial one. Indeed, for \(0<k\le n<e\), the divisibility condition \(e\mid k\) is impossible; for \(k=0\), the unique contributing term is \(j=0\), whose coefficient is one. Thus one may replace every high divisor factor by one before applying finite-product coefficient transport.

4. The surviving divisor set is \(\{e:e\mid d,\ 1\le e\le n\}\). Every omitted element of \([1,n]\) has \(\nu_d(e)=0\), and \(P_{n,e,0}=1\) as an exact polynomial, since all positive-multiplicity coefficients vanish. Inserting those factors therefore gives the exact product over \([1,n]\). The bijection \(i\mapsto i+1\) then gives the literal `Fin n` product.

5. The normalized statement includes \(n=0\): both products have constant coefficient one, and `Fin 0` is empty. Positivity of \(d\) is retained because the divisor Möbius identity is used only at positive indices. No division by zero arises: every divisor used in the factor step is positive. The ordinary cyclotomic endpoint deliberately requires \(n\ge2\); no degree-one sign identity is silently used.

6. For the pair endpoint, each part \(1\le e\le n<q\) satisfies \(q\nmid e\). The previously checked arithmetic theorem `mobiusQuotient_mul_prime` gives
   \[
   \nu_{qd}(e)=-\nu_d(e).
   \]
   This includes off-divisor cases. Commutativity changes \(qd\) to the catalog's \(dq\). Apply the ordinary coefficient identity separately at \(d\) and \(dq\), rewrite the bounded exponents, and add the two coefficient equalities. No separate reciprocal-polynomial assertion is required.

## Public Lean endpoints

All three declarations are in namespace `A086811Review`:

| Declaration | Hypotheses | Conclusion |
|---|---|---|
| `normalizedCyclotomic_coeff_eq_finite_product` | `d > 0`, `k ≤ n` | Degree-`k` coefficient of normalized `F_d` equals the explicit finite grid product coefficient. |
| `cyclotomic_coeff_eq_finite_product` | `d > 0`, `2 ≤ n` | Degree-`n` coefficient of ordinary `Φ_d` equals the same product coefficient. |
| `cyclotomic_pair_coeff_eq_finite_products` | `d > 0`, `2 ≤ n`, `q.Prime`, `n < q`, `¬ q ∣ d` | Degree-`n` coefficient of `Φ_d + Φ_(d*q)` equals the explicit sum of positive- and negative-exponent products. |

`CyclotomicCoefficientBridgeGuard.lean` contains exactly three root-qualified literal `example` blocks, in this order. It contains no imports, namespaces, print commands, or runner directives. The public conclusions are expanded in full, so the guards do not merely restate a custom coefficient-bridge predicate.

## Assembly dependencies

Append `CyclotomicCoefficientBridgeTail.lean` after source bodies providing:

- The original `OMA.Research.A086811.factorCoeff` definition and coefficient-table lemmas.
- `A086811Review.mobiusQuotient` and `mobiusQuotient_mul_prime`.
- The normalized-unit module, particularly `normalizedCyclotomic_series_eq_moebius_product` and `normalizedCyclotomic_coeff_eq`.
- `PowerSeriesFiniteCoefficients.lean`, providing `finite_monomial_factor_coeff` and `powerSeries_product_coefficients_eq`.
- The geometric inverse helper and `UnitFactorCoefficientsTail.lean`, providing `oneSubPowUnit_zpow_coeff_eq_finite_factor`.

The tail itself has no imports and opens its own namespace and noncomputable section. It introduces one finite-factor definition and four private elementary helpers before the three public endpoints. No runtime or previously frozen source was modified.

The pair conclusion is intentionally identical to the coefficient expression of `finite_product_coefficient_weighted_sum_even`. For a divisor \(d\mid M\), the condition \(q\nmid M\) implies \(q\nmid d\). Substitution under the weighted divisor sum then transfers the finite-grid parity theorem to the actual cyclotomic numerator. That final specialization and the small-index/catalog normalization steps remain the responsibility of the integration module; they are not asserted by this tail alone.

## Primary API references

These official Mathlib documentation pages were used to check the proof interfaces. The actual authority for Lean acceptance remains the pinned runtime, not the current web documentation.

- [Finite product filtering and extension](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html): `Finset.prod_filter` and `Finset.prod_subset`.
- [Finite product reindexing](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Defs.html): `Finset.prod_bij`.
- [Natural divisors](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Divisors.html): `Nat.mem_divisors` and `Nat.pos_of_mem_divisors`.
- [Möbius function](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html): `ArithmeticFunction.moebius_eq_or` and multiplicative Möbius inversion.
- [Power series basics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html): polynomial coercion and coefficient convolution interfaces used in the dependency modules.

No new finite numerical scan is used as evidence for this universal identity.
