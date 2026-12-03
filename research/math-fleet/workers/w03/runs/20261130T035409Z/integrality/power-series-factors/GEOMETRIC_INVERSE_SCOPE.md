# Authored candidate: finite geometric inverse coefficients

This packet belongs exclusively to `tharunekam/open-math-agents`. It adds one
generic coefficient lemma and one literal guard in a separate next-batch tail.
It changes no previously frozen source, runtime, workflow, or request.

For an actual unit `U` of `PowerSeries ℤ` whose value is `1-X^e`, the lemma
identifies every inverse coefficient at `k<=n` with the coefficient of the
finite integer polynomial `sum_{j=0}^n X^(e*j)`. It retains `e>0`, the exact
unit-value hypothesis, and the coefficient cutoff explicitly. It uses the
unit-group inverse, not a field-only inverse of an arbitrary power series.

The proof uses the exact geometric product
`(1-X^e) S = 1-X^(e*(n+1))` and the unit inverse law to obtain
`S = U^(-1) - X^(e*(n+1))*U^(-1)`. Since `e*(n+1)>=n+1>k`, the remainder's
degree-`k` coefficient is zero. Finite sum reindexing and the two explicit
monomial coefficient formulas connect the series sum to the requested
polynomial. The proof includes `n=0,k=0`; no positive-cutoff premise is hidden.

This tail requires only `import Mathlib` and does not depend on the newly
authored cyclotomic unit definitions. Its intended specialization uses their
positive-index elementary-unit value theorem. Product coefficient congruence,
the other exponent cases, cyclotomic identification, divisor parity, and final
target normalization are separate work owned by the parent or other authors.

## Current status

This is the author's candidate and construction note. It has not been
independently reviewed or compiled. The parent is the independent reviewer;
the author does not certify its own source. A later exact guarded compiler run
must check the one selected declaration and original-type guard with allowed
axiom reports. No integrality, nonnegativity, or catalog-completion claim is made.

## Official API references consulted

- [Finite geometric product](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/GeomSum.html): `mul_neg_geom_sum`.
- [Power-series coefficients](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html): `coeff_X_pow_mul'` and `coeff_X_pow`.
- [Finite index reindexing](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/BigOperators.html): `Fin.sum_univ_eq_sum_range`.
- [Polynomial monomials](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Basic.html): `coeff_monomial_apply`.
- [Coefficient linear map](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Coeff.html): `Polynomial.lcoeff`.

Current documentation supports API preparation; it does not establish
elaboration at the pinned compiler.
