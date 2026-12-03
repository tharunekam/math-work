# Quarter-dilation comparison in the existing exact table

**Result:** The inequality `A_(2m)(1) >= A_m(1)/4` has no observed failure for
`1 <= m <= 16` in the existing w10 table. All sixteen differences are strictly
positive. This is a transformation of the already published exact data for
degrees 2 through 32, together with the proved zero boundary at degree one.
No partition scan was repeated or extended.

## Exact data and normalization

The input is
[`GROUPED_PROBE.json`](https://github.com/tharunekam/open-math-agents/blob/9ce33c73cbe0b4175331ca7e02b642dc1fcd199f/research/math-fleet/workers/w10/runs/20261130T040152Z/sign-route-audit/GROUPED_PROBE.json),
Git blob `902e07a5c8ca1f81997cced3289a0046ec477df9`, and its exact producer
[`grouped_probe.py`](https://github.com/tharunekam/open-math-agents/blob/9ce33c73cbe0b4175331ca7e02b642dc1fcd199f/research/math-fleet/workers/w10/runs/20261130T040152Z/sign-route-audit/grouped_probe.py),
Git blob `05703c97dcb31aae187528c38d95e9ab7f70714d`. Both are retained byte-for-byte
under `inputs/`. The data's recorded producer hash agrees with that source.

The stored totals are the original scaled cyclotomic averages, rather than
the normalized `F_n(1)`. The producer sums `n*product(local)/z_lambda`, where
each `local` is the prime times its unnormalized local divisor sum. Therefore

\[
F_n(1)=\frac{\text{stored total at }n}
 {n\prod_{p\le n}(p+1)}.
\]

The product is over primes and is positive. Starting with `A_1=F_1=0`, the
existing proved transfer reconstructs every needed odd-prime average exactly:

\[
A_n=3F_n\ (n\text{ odd}),\qquad
A_{2m}=F_{2m}-F_m/2+A_m/3.
\]

The new script checks every stored total against its order-group sum, uses
rational arithmetic throughout, and writes all reconstructed values and
sixteen comparisons to `EXISTING_RANGE_RESULT.json`.

## Selected exact comparisons

| `m` | `A_m(1)` | `A_(2m)(1)` | `A_(2m)(1)-A_m(1)/4` |
| --- | ---: | ---: | ---: |
| 1 | 0 | 1/2 | 1/2 |
| 2 | 1/2 | 1/4 | 1/8 |
| 7 | 1/6 | 23/96 | 19/96 |
| 8 | 5/24 | 425/4032 | 215/4032 |
| 16 | 425/4032 | 91307/483840 | 78557/483840 |

The smallest recorded difference is `215/4032` at `m=8`. Among the comparisons
with a positive denominator, the smallest ratio `A_(2m)/A_m` is `1/2` at
`m=2`. These minima concern only this finite table.

The known negative all-even-part block at degree 14 is consistent with the
positive difference `19/96` above: that block and the full odd-prime average
are different quantities. The calculation supplies no counterexample to the
quarter-dilation criterion, and supplies no universal proof of it.

## Exact remaining analytic obligation

The sufficient route still requires both

\[
A_m(1)\ge0\quad(m\text{ positive odd}),\qquad
A_{2m}(1)-A_m(1)/4\ge0\quad(m\ge1).
\]

The recurrence alone does not establish these inequalities. A useful common
ambient-modulus form of the second obligation follows from the already proved
odd-divisor stabilization. Let `O_(2m)` and `D_(2m)^odd` be the source's odd
modulus and positive odd-prime normalizer, and let
`H_d(x)=cosh(log C_d(x))-1`. Then the exact defect is

\[
\frac1{D_{2m}^{\rm odd}}
\sum_{d\mid O_{2m}}\frac1d
[x^{2m}]\left(H_d(x)-\frac14 H_d(x^2)\right).
\]

Thus the remaining comparison is an explicitly specified coefficient inequality
for a finite weighted sum at one common modulus. Termwise positivity in `d`,
in partition shape, or in even order is not assumed. The finite table above
does not justify any extension of its range. The separate uniform positive
excess-strip work is outside this check.
