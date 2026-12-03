# Normalized cyclotomic unit identity

Project: `tharunekam/open-math-agents` only. This new directory does not modify previously frozen sources or any repository worktree files. The Lean source is a candidate until its exact bytes pass the pinned native runner.

## Owned obligation

The file proves the exact identity in `Units (PowerSeries ℤ)`

\[
U_d=\prod_{e\mid d}V_e^{\mu(d/e)}\qquad(d>0),
\]

where `U_d` has value `1-X` at `d=1` and value `Phi_d` otherwise, while `V_e` has value `1-X^e` for `e>0`. The unit `V_0` is defined to be one solely to make the sequences total; zero is never a divisor of positive `d`.

The proof first establishes `prod_{e|d} U_e=V_d`, changing the first cyclotomic sign exactly once, and then invokes Mathlib's multiplicative Möbius inversion in a commutative group. It does not use the cyclotomic identity in a rational-function field, construct an embedding of that field into power series, or postulate the desired reciprocal identity.

The units are explicit records using `PowerSeries.invOfUnit` with constant unit one. Their values remain integral formal power series.

## Definitions and public endpoints

All names below are in namespace `A086811Review`.

- `normalizedCyclotomic (d : ℕ) : Polynomial ℤ`.
- `unitOfConstantOne (f : PowerSeries ℤ) (hf : constantCoeff f = 1) : (PowerSeries ℤ)ˣ`.
- `normalizedCyclotomicUnit (d : ℕ) : (PowerSeries ℤ)ˣ`.
- `oneSubPowPolynomial (e : ℕ) : Polynomial ℤ`.
- `oneSubPowUnit (e : ℕ) : (PowerSeries ℤ)ˣ`.
- `oneSubPowUnit_coe_of_pos`: the value of `oneSubPowUnit e` is `1-X^e` for `e>0`.
- `normalizedCyclotomicUnit_eq_moebius_product`: the exact unit identity above.
- `normalizedCyclotomic_series_eq_moebius_product`: its coercion to a product in the ambient power-series ring.
- `normalizedCyclotomicUnit_coeff_eq`: for every `n>=2`, the degree-`n` coefficient of the unit value equals the coefficient of the ordinary `Polynomial.cyclotomic d ℤ`.

The root agent separately owns the finite-factor coefficient bridge, including the geometric inverse coefficients. The coordinator separately owns the finite-grid parity composition. Neither is duplicated here.

## Full integration plan

For `d>0`, use the series identity. For the desired coefficient cutoff `n`, factors with `e>n` agree with one through degree `n`; insert the missing indices `1<=e<=n` with exponent zero. This gives factors with the already defined `mobiusQuotient d e`.

For each `e>0` and each exponent `z` in `{-1,0,1}`, the low coefficients of `oneSubPowUnit e ^ z` are represented by

\[
\sum_{k=0}^n\operatorname{factorCoeff}(z,k)X^{ek}.
\]

The root's generic finite-factor bridge then identifies the degree-`n` coefficient with the product indexed by `Fin n`, using weights `i+1`. The coordinator's finite-grid parity theorem applies directly to the two exponent signs.

To get the second cyclotomic polynomial, apply the same normalized identity to `d*q`, then use the arithmetic helper `mobiusQuotient_mul_prime` at `p=q,u=d,e=i+1`. The hypotheses `i+1<=n<q` imply `q` does not divide `i+1`, and `q` does not divide `d` is an explicit input. Thus every relevant exponent changes sign. No separate reciprocal/q-removal theorem needs to be reconstructed.

Finally, the degree-at-least-two endpoint removes the `Phi_1` sign exception. This yields the requested exact equality with the two finite products. The parity and rational-normalization modules can then prove the integrality half after their remaining boundary cases and native checks are satisfied. None of these identities proves nonnegativity.

## Same-repository reuse audit

The inspected current snapshots were:

- w07 `d9b77c24f0dd730517741ce0a29b9c6dd5d95ce2`.
- w10 `07f9d72997d451b8e1d0f7c9b3d721968a642eca`.

Relevant w07 files are under `research/math-fleet/workers/w07/verification/`:

- `CyclotomicBridge.lean` supplies integer/rational normalization and reduction to an even numerator.
- `TruncatedCyclotomicPair.lean` supplies `CoeffEqThrough`, multiplication and inverse uniqueness, plus the specialized cyclotomic pairing under `4|d` and a prime in the even-index range.
- `CyclotomicNumerator.lean` assembles that specialized coefficient identity with divisor-pairing arithmetic.

w10's `runs/20261130T040152Z/helper-checks/a086811/batch3/IntegrationTail.lean` assembles the same specialized route. Those files do not state the generic normalized Möbius-product identity proved here. They remain useful for normalization and coefficient-agreement infrastructure, without needing their special `4|d` route to be duplicated.

A read-only fetch downloaded the current objects but did not update the preexisting remote-tracking refs because their histories had moved non-fast-forward. The audit used the exact object hashes returned by `git ls-remote`; no checkout, index, worktree, or remote branch was changed.

## Official API sources

The following official public Mathlib documentation was consulted. Current documentation is an API aid, not proof that the pinned environment has accepted this candidate.

- [Cyclotomic polynomial identities](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.html): `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`, `Polynomial.cyclotomic_coeff_zero`, and the first cyclotomic convention.
- [Multiplicative Möbius inversion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html): `ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq`.
- [Divisor products](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Divisors.html): `Nat.prod_divisorsAntidiagonal'` changes the antidiagonal formulation to the quotient exponent `mu(d/e)`.
- [Integral power-series inverses](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Inverse.html): `PowerSeries.invOfUnit`, `mul_invOfUnit`, and `invOfUnit_mul`.
- [Polynomial inclusion in power series](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html): coefficient-preserving coercions and their ring structure.

Only this project and official public Mathlib documentation were opened. No other GitHub repository was accessed.
