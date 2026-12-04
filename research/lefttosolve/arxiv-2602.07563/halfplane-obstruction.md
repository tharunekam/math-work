# The saturated half-plane strengthening fails at square size ten

This is an exact finite algebraic result about the transform supplied by Wästlund's recurrence. It does **not** refute the stated unit-disk conjecture. It also does not affect the proved saturated half-plane region `m >= 18k`.

The qualitative failure of a half-plane strengthening is already visible in [Wästlund's paper, Section 4.2 and Figure 5](https://arxiv.org/html/2602.07563v1#S4.SS2), which reports square-size-20 zeros with negative real part. The contribution here is a smaller square-size-10 certificate using only exact rational arithmetic, together with a strict disk certificate for the same polynomial; it is not a claim to have first identified the half-plane obstruction.

Take `k = m = n = 10` and put `u = z/10`. In the notation of the uniform spectral reduction, write

\[
 F(10u)=\frac{P(u)}{D(u)},\qquad
 D(u)=\prod_{i=1}^{10}\prod_{j=0}^{i-1}
 \left(1-\frac{10(i-j)}{i(10-j)}u\right),
 \qquad P(u)=\det(I-uC).
\]

The numerator has degree `45`; all denominator zeros are real and at least `1`. The accompanying exact rational certificate establishes both of the following:

1. `P` has precisely two zeros, counted with multiplicity, in `Re(u) < 1`.
2. Every zero of `P` satisfies `|u| > 1`.

Consequently the recurrence's transform has two actual, uncanceled zeros to the left of the vertical line `Re(u) = 1`, but neither is inside or on the conjectured unit disk. This rules out the stronger all-saturated half-plane assertion as a route to the disk theorem.

## Reproducible exact certificate

Run:

```sh
python resume-0615/wastlund-general-resolvent/check_halfplane_obstruction.py
```

The script uses Python integers and `fractions.Fraction` throughout. It imports the previously archived exact trace implementation; no numerical eigenvalue or polynomial-root approximation enters the result. The full primitive integer coefficient list for `q(s) = P(1-s)` is in `halfplane-obstruction-receipt.json`.

First, Newton identities reconstruct `P` from the 45 power traces of the original quotient. An independent implementation then expands the original triangular recurrence through degree 55, multiplies by its complete denominator `D`, and recovers exactly the same coefficients through degree 45 and zero coefficients at degrees 46 through 55. The degree bound comes from the already proved finite resolvent representation. This check catches normalization and coefficient-order errors without assuming the newer residual-chain representation.

For `q`, all 46 coefficients are strictly positive. Its exact Routh array has no zero pivot. Number rows from zero, with rows zero and one consisting of alternating descending coefficients. Its first-column signs are positive at every row except row `12`, which is negative. There are therefore exactly two sign changes. The Routh criterion places precisely two roots of `q` in the open right half-plane. Under `u = 1-s`, these give the asserted two roots of `P` in `Re(u) < 1`. Since `D` has no root there, neither can cancel.

Independently, apply the Schur recursion to the monic polynomial `lambda^45 P(1/lambda)`. For descending coefficient vector `(a_0,...,a_d)`, every one of the 45 steps satisfies `|a_d| < |a_0|`; the next vector is

\[
 \left(\frac{a_0a_j-a_da_{d-j}}{a_0^2-a_d^2}\right)_{j=0}^{d-1}.
\]

This recursion is valid for real coefficients: on the unit circle the reversed polynomial has the same modulus, and the strict coefficient inequality permits the usual Rouché comparison. Induction gives all 45 eigenvalues of `C` strictly inside the unit disk. The determinant is nonzero, so reciprocation gives `|u| > 1` for all numerator zeros.

The receipt records the integer polynomial, both exact sign conclusions, and hashes of the complete rational Routh first column and Schur reflection sequence. The script deterministically regenerates those sequences. This is an ordinary exact-arithmetic mathematical certificate, not a Lean kernel receipt or an official acceptance of the full registered theorem.

## Relation to the current work

The spectral and residual-chain efforts must continue to target the unit disk. Positive definiteness proving the stronger continuous half-plane statement cannot hold for every saturated size. The existing disk-oriented trace criterion remains viable, as do the general nonsaturated estimates and the saturated `m >= 18k` theorem.
