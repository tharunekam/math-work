# All positive inputs on the first 44 quartic fibers

For every integer $2\le t\le45$, define $B=t^2+2$ and $C=B^4-4B^3+5B^2-3B+1$. There are exactly four positive integers $x$ for which $(1+x)(1+Bx)(1+Cx)$ is a square. In increasing order they are

$$B-1,\quad(t^2-t+1)^2-1,\quad(t^2+t+1)^2-1,\quad(t^3+t)^2-2.$$

The 44 curves give 176 verified input–ordinate pairs. Their all-height certificates cover 376 locally surviving square classes. Of these, 132 use paired Pell equations or a split field, 224 use a single Pell orbit sieve, and 20 use compact modular continued fractions.

| Parameter | Coefficient B | Coefficient C | All positive inputs |
|---:|---:|---:|---|
| 35 | 1227 | 2259235957474 | 1226, 1418480, 1590120, 1841268098 |
| 45 | 2027 | 16848360958274 | 2026, 3924360, 4289040, 8311968898 |

These last two curves account for 32 and 16 square classes, respectively. The [first 37 curves](QuarticEffectiveFibers.md), [four additional curves in this interval](CompactQuarticFibers.md) and [the parameter 39](Quartic39AndFibonacci.md) supply the other 42. The result concerns this finite range of the quartic family. The original six-input existence problem remains open.

## Proof for the last two parameters

Write $1+a_ix=d_i y_i^2$ with $d_i$ squarefree. The [support enumeration](../sadowski-special-fibers/verify_generic_norm_cover.mjs) checks the prime divisors of coefficient differences and tests the resulting square classes. On 36 of the 48 classes the previously published paired or single-orbit calculations suffice. The other twelve are covered by the [compact Pell proof](CompactQuarticFibers.md). Every indicated modulus independently tests the original three affine factors. Congruences for the exponent of a common Pell unit must agree modulo the gcd of their orders. Iterated elimination leaves no compatible exponent for any positive representative on these twelve classes.

| Parameter | First squarefree multiplier | Norm-one unit length | Representatives | Moduli |
|---:|---:|---:|---:|---|
| 35 | 2016723 | 4,237,724 | 5 | 167281 · 23 · 19 · 103 |
| 35 | 613756033 | 6,966,954 | 5 | 167281 · 23 · 67 |
| 35 | 824839707 | 3,256,760 | 5 | 360360 |
| 35 | 753078652491 | 195,880,090 | 5 | 360360 · 19 · 37 |
| 35 | 1236251199 | 6,941,684 | 2 | 360360 |
| 35 | 376232448229 | 121,071,864 | 5 | 360360 |
| 35 | 1128697344687 | 93,068,012 | 5 | 360360 · 19 · 29 · 41 · 67 · 97 |
| 35 | 505626740391 | 40,379,852 | 5 | 360360 · 79 · 103 |
| 35 | 153879071325661 | 11,087,354 | 5 | 360360 |
| 35 | 461637213976983 | 61,971,312 | 5 | 360360 · 31 · 37 · 41 · 73 · 79 · 81 · 89 · 97 |
| 45 | 16848360958273 | 12,810,718 | 5 | 360360 |
| 45 | 16848360958273 | 149,436,172 | 5 | 360360 · 29 · 53 |

The row with first multiplier 1128697344687 uses the second and third coefficients in the norm equation. At parameter 35 the two rows starting at modulus $409^2$ retain the extra information at a prime dividing $B$. The modular matrix pass uses arbitrary-precision signed arithmetic for the initial unreduced quotients. On the line with modulus one and root zero, the norm representative at the fundamental unit step equals the trivial representative multiplied by that unit. The replay checks this shortcut only under those exact hypotheses. All other representative coordinates are evaluated directly at their recorded convergent steps.

The [two new certificates](quartic-final-two.json) record every class, all eight square-root ordinates, and the sizes and periods of the compact calculations. The [replay](verify-quartic-first44.mjs) checks interval coverage and every ordinate against exact integer arithmetic, then recomputes the two new complete fibers. With `--all` it recomputes the all-height certificates for every parameter from 2 through 45.

~~~sh
node verify-quartic-first44.mjs
node verify-quartic-first44.mjs --all
~~~
