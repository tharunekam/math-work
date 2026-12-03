# A direct positive bound for marked-one components

This addendum is authored by `/root/integrality_review` after independently
reviewing the marked-one bridge. It is a separate ordinary mathematical
consequence of that bridge and the previously independently reviewed
quadratic negative-mass bound in `ones-region-research/QUADRATIC_TAIL_AND_REFINEMENT_OBSTRUCTION.md` (SHA256 `4fd7efc3bb83dcf2b108943027a3f63c5fd93035817b886017562998deebcd97`).
It makes no general sign claim for the full marked sum or the quarter defect.

## 1. Factorial markings have the same exact shift

Let `r>=2` be even, `delta>=0`, and `1<=h<=r`. For the falling factorial
`(m)_h=m(m-1)...(m-h+1)`, define

\[
W^{[h]}_{r,r+\delta}
=\sum_{\substack{\lambda\vdash r+\delta\\\ell(\lambda)=r}}
\frac{(m_1(\lambda))_h\,\mathcal M_{r+\delta}(\lambda)}{z_\lambda}.
\]

Then

\[
\boxed{W^{[h]}_{r,r+\delta}
=\frac{P_\delta(r-h)}{(r-h)!}.}
\tag{1}
\]

Indeed, a surviving pattern has `r-s>=h>=1` ones. Its even-moment
coefficient is therefore the same `B_(delta,s)` as before, and its
contribution after marking is `B_(delta,s)/(r-s-h)!`. All other patterns
are zero. At the nonnegative integer `r-h`, the falling factorial
vanishes for `s>r-h`, and division by `(r-h)!` reproduces exactly those
remaining terms. This works for all `delta`, including `r<=delta`.
At `delta=0` it gives the exact positive value `1/(r-h)!`.

The condition `h>=1` matters for this unrestricted identity: marking
annihilates every no-one stratum. The analogous unmarked formula at
`h=0` needs the earlier ones-present hypothesis and cannot be extended
to all `r` by this reasoning. The condition `h<=r` prevents a negative
factorial; if `h>r`, the marked sum is simply zero, outside (1).

## 2. Quadratic positivity after the shift

Assume now `delta>=1` and put `u=r-h`. Suppose

\[
u\ge\delta,\qquad
9(u-\delta+1)\ge16\delta(\delta-1).
\tag{2}
\]

Then

\[
\boxed{
W^{[h]}_{r,r+\delta}\ge
\frac{\alpha_\delta}
{10\cdot2^\delta\delta!\,(r-h-\delta)!}>0,
\qquad \alpha_\delta=\frac{2+(-1)^\delta}{3}.}
\tag{3}
\]

Here is a direct justification rather than an application of an
even-argument theorem to an odd argument. For every original even-moment
excess pattern, the prime-two factor is still exactly `alpha_delta`.
The already proved absolute stratum estimate is

\[
\sum_{\ell(\alpha)=\delta-j}|W(\alpha)|
\le\alpha_\delta2^{-\delta}(8/3)^j
\frac{\binom{\delta-1}{j}}{(\delta-j)!}.
\]

Negative weights require `j>=3`. In (1), the denominator for this
stratum is `(u-delta+j)!`. Since `u>=delta`, every such factorial is
defined. Relative to the marked all-twos contribution

\[
\frac{\alpha_\delta}{2^\delta\delta!\,(u-\delta)!},
\]

the same direct estimate bounds the total negative mass by

\[
\sum_{j=3}^{\delta-1}\frac{y_h^j}{j!},\qquad
y_h=\frac{8\delta(\delta-1)}{3(u-\delta+1)}.
\]

Condition (2) gives `y_h<=3/2`. The first term is at most `9/16` and
every successive ratio is at most `3/8`, so the sum is at most `9/10`.
Subtracting this negative mass proves (3). This algebra does not require
the evaluation argument `u` to be even; the evenness belongs to the
original moment coefficients and original cycle count `r`.

The simple sufficient condition `r>=h+2delta^2`, with `r` even, implies
(2). To check it, use `u>=2delta^2>delta` and

\[
9(u-\delta+1)-16\delta(\delta-1)
\ge2\delta^2+7\delta+9>0.
\]

For the single marker `h=1`, the precise condition and bound become

\[
r-1\ge\delta,\qquad9(r-\delta)\ge16\delta(\delta-1),
\]

\[
\boxed{W_{r,r+\delta}\ge
\frac{\alpha_\delta}
{10\cdot2^\delta\delta!\,(r-\delta-1)!}>0.}
\tag{4}
\]

In particular, every even `r>=2delta^2+2` satisfies this sufficient
condition. The stricter simple bound is only convenient; (4) retains
the sharper explicit inequalities, including the `delta=1` boundary.

## 3. What this supplies to the prime-extension route

The marked-one bridge identifies the signed lower-degree coefficient
with the sum of these marked components, up to the positive prime-two
factor and an overall minus sign. Formula (4) supplies positive
components in an explicit uniform region, hence components of known
negative sign in the corresponding signed coefficient.

It does not prove every marked component is positive, does not prove
the sign of their complete sum, and does not show that the smaller-modulus
quarter defect can pay the full prime-extension loss. Those remain
aggregate inequalities. No step-two Newton certificate at even
arguments is being applied to a half-integer parameter or to an
odd-cycle component.

The proof is algebraic and uses no new range computation or Lean run.
