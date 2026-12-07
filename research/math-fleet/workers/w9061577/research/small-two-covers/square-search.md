# Rational points through projective height 4096

The independent square sieve checked all reduced fractions $s/t$ with $1\le t\le4096$ and $|s|\le4096$, and the projective point at infinity, on all 113 certified models. A point is counted once up to negation of its ordinate. Its modular filters test whether the binary quartic is a square modulo 64, 27 and the odd primes 5 through 43. Every surviving primitive pair is checked with exact integer square roots. The $x$-covariant gives an original elliptic abscissa and a second exact square root verifies the returned rational ordinate. Run `node square-search.mjs 4096` and compare stdout against `square-search-4096.json`. The source models and transformation checker are in this directory. The denominator bound concerns the small chart.

Of 113 forms, 17 yield a rational witness. In particular, the prior PARI calculation at [bcb2c86b](https://github.com/tharunekam/math-work/tree/bcb2c86b84239e6be0f3a22fdc66aaae710afc09/research/math-fleet/workers/w9061577/verification/signed-pairs-65-256/selmer-and-good/good) reported rank interval $[0,2]$ and zero supplied generators at $j=-251,67,131$. Each now has a nonintegral rational abscissa on the original short integral Weierstrass equation, so the corresponding point has infinite order by the Nagell–Lutz theorem. The resulting unconditional rank intervals are $[1,2]$ in those three fibers.

| Signed pair sum | Cover | Primitive small-chart pair | Rational abscissa on original model |
|---:|---:|---:|---:|
| −251 | 3 | (127,92) | 5811364645281858/6046462081 |
| 67 | 3 | (27,1) | 4468085274774/124121881 |
| 131 | 3 | (−1279,2281) | 23420398490741677218/21027479738329 |

The full receipt gives the rational ordinates and all other points. A rational point on these elliptic curves need not have the coordinate divisibility required for an original solution at 8782.
