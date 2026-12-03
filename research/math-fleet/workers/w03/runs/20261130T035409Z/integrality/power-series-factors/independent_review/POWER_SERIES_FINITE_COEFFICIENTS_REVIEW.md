# Power-series and finite-polynomial coefficient transport review

Verdict: **PASS for ordinary mathematics, exact statement scope, and literal guards**. The reviewer did not author or edit this source. Pinned native elaboration and axiom reports remain required.

Repository: `tharunekam/open-math-agents` only. Reviewer: `/root/github_triage`.

## Frozen inputs

Source `PowerSeriesFiniteCoefficients.lean`: 2,945 bytes, SHA256 `5ed500eddbc800867e92829c193d2f8d483089841dda3c1b38326b0894d0ae76`, Git blob `f64caf77cc77b3eba009e050d4119a6a5a684702`.

Guard `PowerSeriesFiniteCoefficientsGuard.lean`: 698 bytes, SHA256 `d695e2a3d19ac67ef7395d54e731ccb56324ba833f3c1818fe362c0bbed881f7`, Git blob `c9aedb4e5b675ff12499cccef459f39c596fba0b`.

Both manifest entries match all three identities. The source imports only Mathlib and introduces two public theorems, with no axiom, proof placeholder, executable directive, or assumed cyclotomic identity.

## Finite-product transport

`powerSeries_product_coefficients_eq` quantifies over an arbitrary index type with decidable equality, an arbitrary finite set, a natural cutoff, integral power-series factors, and integral polynomial factors. It assumes coefficient agreement for each included factor at every degree at most the cutoff. It concludes coefficient agreement of the products at every such degree. It does not require finite cardinality of the whole index type, positive cutoff, constant coefficient one, unit factors, or a degree bound on the polynomials.

The finite-set induction is sound. Empty products are one. On insertion, the power-series and polynomial multiplication formulas use the same finite antidiagonal. If a pair lies on the antidiagonal of k, both coordinates are at most k, and hence at most n. The new-factor hypothesis and induction hypothesis therefore replace the two coefficients term by term. The proof restricts the factor hypothesis to the smaller finite set explicitly. No high-degree coefficient can enter a degree-k convolution.

The empty-set, cutoff-zero, and zero-factor cases are included. Multiplicity of distinct indices is retained; no injectivity or relabeling assumption is introduced.

## Bounded monomial factor

`finite_monomial_factor_coeff` assumes positive e and k at most n. For arbitrary signed integer coefficient function c, the degree-k coefficient of the sum over j in Fin(n+1) of c(j) X^(e*j) is c(k/e) when e divides k, and zero otherwise.

If e divides k, j0 = k/e lies in the finite range because k/e is at most k, which is at most n. Its degree is exactly k by natural-number divisibility. Positivity of e makes multiplication by e injective, so every other summand has coefficient zero. If e does not divide k, every candidate equality e*j=k would be a divisibility witness, a contradiction. The use of a natural quotient is exact on the divisibility branch. Coefficients c may be negative, zero, or arbitrary; no positivity claim is made.

The boundary k=0 is included and selects j0=0. The case e>n gives only the constant coefficient through degree n. The case n=0 is valid. The positive-e restriction is necessary: without it, multiple multiplicities would have degree zero.

## Literal guards and API check

The two raw examples preserve every hypothesis and the complete polynomial/power-series expressions. They use root-qualified core types and call the intended declarations. No extra assumption, custom target alias, or weakened degree condition appears.

Current primary documentation confirms that PowerSeries.coeff_mul and Polynomial.coeff_mul both use Finset.antidiagonal with first-coordinate and second-coordinate coefficients in the same order. It also confirms the positive multiplier cancellation signature and the natural quotient bound. Polynomial.lcoeff exposes coefficient extraction as a linear map, allowing the finite sum rewrite. These checks assess API plausibility; current online documentation is not a receipt from the pinned compiler.

Primary API references:

- https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html#PowerSeries.coeff_mul
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Coeff.html#Polynomial.coeff_mul
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Coeff.html#Polynomial.lcoeff
- https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Basic.html#Nat.eq_of_mul_eq_mul_left
- https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Div/Basic.html#Nat.div_le_self

## Scope

This is a generic coefficient bridge, not a proof that cyclotomic coefficients equal the partition factors. It does not prove the full integrality conjunct, nonnegativity, or the catalog target. No compiler was invoked in this review.
