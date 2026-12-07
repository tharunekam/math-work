# Rational points through projective height 4096

The independent square sieve checked all reduced fractions $s/t$ with $1\le t\le4096$ and $|s|\le4096$, and the projective point at infinity, on all 113 certified models. A point is counted once up to negation of its ordinate. Its modular filters test whether the binary quartic is a square modulo 64, 27 and the odd primes 5 through 43. Every surviving primitive pair is checked with exact integer square roots. The $x$-covariant gives an original elliptic abscissa and a second exact square root verifies the returned rational ordinate. Run `node square-search.mjs 4096` and compare stdout against `square-search-4096.json`. The source models and transformation checker are in this directory. The denominator bound concerns the small chart.

Of 113 forms, 17 yield an explicit rational point. For $j=-251,67,131$, each displayed point has nonintegral abscissa on the short integral Weierstrass model, so it has infinite order by the Nagell–Lutz theorem. The [effort-zero good-reduction table](https://github.com/tharunekam/math-work/tree/bcb2c86b84239e6be0f3a22fdc66aaae710afc09/research/math-fleet/workers/w9061577/verification/signed-pairs-65-256/selmer-and-good/good) had a $[0,2]$ interval at these three values. The independent [earlier 384-row audit](https://github.com/tharunekam/math-work/blob/86380f12231d2bbddf0aa1a375b7233d69d70172/research/math-fleet/workers/w9061577/verification/pair-sums-65-256/rows.ndjson) already reports $[2,2]$ in its descent calculation at $-251$ and in its component calculation at $67,131$. Thus the contribution here is the exact small-chart parameter and original rational point in each identified covering class. In particular the class-3 representative at 67 supplies the starting point for the separate second descent. These witnesses leave the stronger previously obtained rank intervals intact.

| Signed pair sum | Cover | Primitive small-chart pair | Rational abscissa on original model |
|---:|---:|---:|---:|
| −251 | 3 | (127,92) | 5811364645281858/6046462081 |
| 67 | 3 | (27,1) | 4468085274774/124121881 |
| 131 | 3 | (−1279,2281) | 23420398490741677218/21027479738329 |

The full receipt gives the rational ordinates and all other points. A rational point on these elliptic curves need not have the coordinate divisibility required for an original solution at 8782.
