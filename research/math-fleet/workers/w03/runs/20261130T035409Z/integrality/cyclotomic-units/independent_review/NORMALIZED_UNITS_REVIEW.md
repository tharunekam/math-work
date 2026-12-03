# Independent review: normalized cyclotomic units

## Verdict and identities

**PASS for ordinary mathematics, exact statement scope, and static source review.** The source proves the normalized cyclotomic Möbius-product identity in actual units of integral formal power series. The central identity is derived from the divisor product and multiplicative Möbius inversion; it is not assumed as a hypothesis.

| Artifact | SHA256 |
| --- | --- |
| `NormalizedCyclotomicUnits.lean` | `64aa6ffba14350b3fca777b72ec426767266b47507f70d039b52511f753fab51` |
| Current four-example `NormalizedCyclotomicUnitsGuard.lean` | `30868b0922432d9194f455b09ef82241979f3b642cec0d50e5158c0693116e80` |

The reviewer did not author or modify either file. No compiler was run by this reviewer. The current guard supersedes the separate-module inspection guard, whose import, namespace, and print directives did not fit the existing runner contract. The replacement is a new explicitly frozen artifact; the source is unchanged. The review binds the replacement's exact four examples.

## Constant terms and integral units

The normalized polynomial equals `1-X` at index one and the ordinary integral cyclotomic polynomial otherwise. Its constant coefficient is one: this is immediate at index one, follows from the existing convention at index zero, and follows from the standard cyclotomic constant-coefficient theorem for indices greater than one.

The unit constructor uses the given power series as its value and `invOfUnit 1` as its inverse. The constant-coefficient hypothesis is exactly the premise of the two inverse identities, so this constructs an actual unit over `PowerSeries ℤ`. No field extension, rational-function embedding, or assumed inverse is involved. Negative Möbius exponents are ordinary integer powers in the commutative group of these units.

The auxiliary sequence has polynomial value `1-X^e` at positive `e`. Its index-zero value is defined to be one solely to make the sequence total. Every divisor of positive `d` is positive, and the Möbius inversion statement only quantifies over positive inputs. Consequently the special zero value does not alter any product used by the theorem.

## The unique sign correction

For `d>0`, the divisor one occurs exactly once. Removing it leaves the same product of ordinary cyclotomic polynomials in both the normalized and unnormalized expressions. The ordinary product is `X^d-1`, with the factor at one equal to `X-1`. Replacing only that factor by `1-X` negates the whole product once, giving `1-X^d`.

The source proves this with the erased-divisor product and two explicit multiplication identities. There is no parity assumption on the number of divisors and no accumulated sign depending on `d`. The case `d=1` is included: the remaining product is empty and equals one.

Coercing the unit product into the power-series ring gives the polynomial divisor product. Equality of unit values then establishes the identity in the unit group. The separate finite-product coercion lemma preserves the exact factors.

## Möbius inversion and coefficient recovery

Mathlib's commutative-group inversion theorem transforms the positive-index identity `prod_{e|d} U_e=V_d` into the antidiagonal product of `V_b` raised to `mu(a)`, for `a*b=d`. The primed divisor-antidiagonal reindexing substitutes `a=d/e`, `b=e`. Its orientation matches the source's final symmetry operation and yields

\[
U_d=\prod_{e\mid d}V_e^{\mu(d/e)}\qquad(d>0).
\]

Coercion from units preserves the finite product, proving the ambient-series version as well. These are exact untruncated identities.

For degree at least two, the coefficient of the normalized polynomial equals that of the ordinary cyclotomic polynomial. Away from index one the polynomials are identical. At index one, both `1-X` and `X-1` have zero coefficients in these degrees. The coefficient-preserving polynomial inclusion yields the unit-value coefficient endpoint. This argument does not assert equality of the two polynomials at index one, equality of their low coefficients in degrees zero or one, or equality of their inverses.

## Guard and API review

The four current raw examples check, in order, the unit product identity, its ambient-series version, the ordinary-cyclotomic degree-at-least-two coefficient endpoint, and the positive-index value of the elementary unit. All positivity and degree hypotheses are retained. The series and coefficient statements use the actual `PowerSeries ℤ`, `Polynomial.cyclotomic`, `ArithmeticFunction.moebius`, and natural quotient. The explicitly reviewed source definitions give the meaning of the named units and normalization.

The current official documentation confirms the used interfaces and argument order for [cyclotomic products and constant terms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.html), [group Möbius inversion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html), [primed divisor-antidiagonal reindexing](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Divisors.html), and [integral series inverses](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Inverse.html). No static API blocker was identified. Current documentation is not a pinned compiler receipt.

## Remaining boundary

The result supplies the exact cyclotomic unit identity. Matching its low coefficients to the finite coefficient table, deleting factors above the cutoff, inserting missing factors with zero exponent, and combining the two exponent signs remain separate bridges. The already accepted prime-insertion exponent lemma can then address a prime above the degree that avoids the divisor index. The final normalization and small-degree cases also remain separate. This packet establishes no full integrality conjunct, nonnegativity, catalog acceptance, or novelty claim.
