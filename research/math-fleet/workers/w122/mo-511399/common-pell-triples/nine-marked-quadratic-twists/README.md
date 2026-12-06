# Every marked chart on nine additional quadratic twists

The earlier twist search on the eleven five-input branch shapes found positive marks on nine nonoriginal twists. Each of those nine rational isogeny classes is now completely classified. There are **ten** primitive marked triples across them and each has **exactly one positive input**. Positive marks in other twists remain possible. [Previously sampled twists and public examples](../all-five-twist-pools/AllFiveShapes.md)

| Primitive shape (p,q) | Squarefree twist | Rank | Primitive coefficients | Unique positive input | Positive square root |
|---|---:|---:|---|---:|---:|
| 53, 104 | 330 | 3 | 99, 195, 2915 | 1 | 7560 |
| 53, 104 | 1045 | 2 | 57, 110, 1045 | 31080 | 14025347281 |
| 53, 104 | 1995 | 2 | 140, 273, 3180 | 88 | 9101445 |
| 53, 104 | 4830 | 3 | 45, 91, 5565 | 8 | 108243 |
| 53, 104 | 4830 | 3 | 161, 320, 6440 | 3 | 94798 |
| 53, 104 | 73005 | 4 | 23715, 24335, 24963 | 1 | 3795792 |
| 104, 125 | 506 | 2 | 4347, 12650, 20592 | 24 | 125115019 |
| 104, 125 | 6061 | 3 | 231, 725, 1276 | 168 | 31832639 |
| 104, 125 | 10266 | 3 | 126, 590, 2301 | 24 | 1538075 |
| 14904, 15125 | 210 | 2 | 35, 1250, 2576 | 1248 | 468046513 |

These nine classes are additional to the eleven original rational isogeny classes. In combination the twenty classes have 35 distinct primitive marked triples, comprising eleven five-input triples and 24 single-input triples. The twist parameters have distinct square classes within their respective primitive branch shapes. The underlying j-invariants differ across distinct shapes, and none equals 0 or 1728. Each class contains a unique curve with full rational two-torsion. [Complete original eleven-class table](../eleven-five-mark-classes/README.md)

## Arithmetic verification

For each squarefree d the integral equation is Y²=Z(Z−dp)(Z−dq). Explicit rational points and complete two-descent give the ranks in the table. Each curve has exactly four torsion points and no odd prime isogeny. The three immediate two-isogenous neighbors all lack full rational two-torsion, as certified by the nonsquare gap products. The global height estimate for shared primes removes the entire duplication gcd at every prime dividing d on doubles. At all other bad primes use the elementary isolated-collision bounds. The reduced square numerator test for Z(2P) proves ĥ(P)>1 on every one of these nine curves. It leaves two candidate abscissas on d=6061. Their directly certified heights exceed four, as required for the doubled points. All other cases have no candidate. The packing-volume index bounds and independent finite-field characters prove that the displayed bases generate the full Mordell–Weil groups modulo torsion. [Shared-prime height estimate](../split-global-height/GlobalBound.md)

| Twist | Index primes checked through | Integer word cap | Exact group words | Eligible abscissas | Positive divisors inspected |
|---:|---:|---:|---:|---:|---:|
| 330 | 4 | 11 | 160 | 12 | 54908 |
| 1045 | 2 | 7 | 31 | 4 | 4517 |
| 1995 | 3 | 6 | 23 | 3 | 21096 |
| 4830 | 5 | 12 | 176 | 10 | 100734 |
| 73005 | 24 | 10 | 486 | 13 | 150474 |
| 506 | 3 | 6 | 24 | 3 | 78728 |
| 6061 | 5 | 9 | 170 | 9 | 71172 |
| 10266 | 5 | 7 | 160 | 9 | 33687 |
| 210 | 3 | 6 | 29 | 3 | 27648 |

The positive-chart denominator inequality, canonical-height enclosures, directed real logarithms, unimodular lattice checks and exact finite searches follow the previous four-class argument. Here rank is at most four, q<1.1·10⁷, and all the short-model, height and period-area quantities remain below the common David parameter 1000. The initial M<10³⁵⁰ bound therefore applies unchanged. For every candidate abscissa the complete divisor test recovers every integral positive chart and checks its original square. [Complete effective derivation](../eleven-five-mark-classes/README.md)

Run `node verify.mjs` to reproduce all nine complete classifications. The independent theorem on the eleven simultaneous sign distributions and its own verifier are in [TwistSigns.md](TwistSigns.md).
