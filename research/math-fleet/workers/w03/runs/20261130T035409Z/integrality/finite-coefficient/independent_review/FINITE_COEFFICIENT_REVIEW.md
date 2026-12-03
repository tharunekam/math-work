# Independent review: finite polynomial coefficient expansion

## Verdict

**PASS for ordinary mathematical correctness, exact literal statements, and static API preparation.** Both public statements are actual coefficient identities, proved by finite distributivity and monomial arithmetic. The desired coefficient expansion is not assumed as a hypothesis. No static blocker was identified. Actual compilation at the pinned Lean/Mathlib versions is still required; this review makes no kernel claim.

This reviewer did not author or edit the source, guard, or scope document. The review is confined to the same project artifacts and current official mathematical API documentation. It does not alter or extend the frozen third helper profile.

## Artifact binding

| Artifact | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| `FiniteCoefficientExpansion.lean` | 2727 | `8a0d98caa319d800bee602e2ce979f762e847bffcd77aa7732a2776e3bca0760` | `4e691928d362c2f44cb5892f89b8ffc0501d114b` |
| `FiniteCoefficientExpansionGuard.lean` | 1058 | `6e10ca2be30cc4b2cec6f982a12d5ca5d5be09783528e536996413806dab63d8` | `ae44c90bdfd17f808cfe30f802a5339dbd956cf8` |
| `SCOPE.md` | 1906 | `18fcb89d9b57dbe6e8ee1e82c8d2ee0870bba4d67bdb1c1b8de8af29d8fedb23` | `0d4fde59a13f4ed3527534c953ee02974531ed5c` |

The public declarations are `A086811Review.coeff_prod_finite_monomial_sum` and `A086811Review.coeff_symmetrized_finite_product`.

## Checked argument

For a finite type of indices, natural weights `w_i`, a natural bound `K`, and arbitrary integer coefficients `c_{i,k}`, expand the product

\[
\prod_i\left(\sum_{k=0}^K c_{i,k}X^{w_i k}\right).
\]

Finite distributivity indexes its terms by all functions `m` from the index type to `Fin(K+1)`. Each term has coefficient `prod_i c_{i,m_i}` and degree `sum_i w_i*m_i`. The private finset induction proves this monomial-product formula: the empty product is `monomial 0 1`, and insertion uses monomial multiplication. Additivity of coefficient extraction then gives the public formula with the explicit equality of weighted degree to `n`.

The second theorem applies that identity to each of two actual polynomial products. The two sums use the same finite index type and the same degree constraint. Adding termwise gives the sum of the two contribution products when the constraint holds and zero otherwise. No comparison of different index sets or cancellation assumption is needed.

The quantifiers allow signed or zero coefficients, equal or zero weights, and arbitrary natural `K,n`. These edge cases are mathematically valid. For an empty index type there is one empty multiplicity function; both sides are the coefficient of `1`, or of `2` for the paired statement. For `K=0`, each factor has only its constant monomial and the multiplicity-function type is still nonempty. When weights vanish, multiple choices can contribute to degree zero; the full finite-function sum counts all of them. The theorem does not silently collapse such choices to distinct integer partitions.

## Guard and API check

Both original guard examples repeat the full polynomial products, finite-function sums, integer codomain, natural weights, bounds, and exact degree condition. They use qualified standard `Polynomial.monomial`, `Fintype`, `DecidableEq`, and `Fin`; no custom definition hides either side. They introduce no additional mathematical premise and retain all source quantifiers.

The full source contains one `import Mathlib`, the private monomial lemma, the two public lemmas, and ordinary proof tactics. It contains no local axiom, proof placeholder, metaprogramming command, unsafe definition, or syntax/option override. Current official documentation confirms the relevant signatures: [finite product-of-sums expansion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Ring/Finset.html#Fintype.prod_sum), [monomial multiplication and extraction](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Basic.html#Polynomial.coeff_monomial_apply), and [the coefficient linear map](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Coeff.html#Polynomial.lcoeff). In particular, `coeff_monomial_apply` tests monomial degree equal to the requested coefficient index, in the same orientation as the source. These references do not replace pinned compiler execution.

## Scope and next boundary

This is generic algebra over the integers. Its intended use with the positive and negative extended Möbius coefficient tables is consistent, but the helper does not identify those finite products with cyclotomic polynomials. A further argument must justify truncation at the needed degree, handle the zero-multiplicity entries when applying occupied-part parity, and connect the resulting coefficient to the target's normalization. The separate low-degree and auxiliary-prime obligations also remain. No full integrality, nonnegativity, catalog acceptance, or novelty conclusion is certified here.

No broad computational tests were added to mirror this finite distributivity proof. The next meaningful verification gate is compiling the exact source and both exact original guard statements, with complete allowed-axiom reports, in a separately reviewed run.
