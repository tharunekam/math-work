# Exact open and closed unit-disk counts of the signed sphere polynomials through level 1024

The input consists of the actual signed sphere counts for all 1023 principal levels 2 through 1024 at 27769147d7fb329dddb1671e58eda862e7a092c1. For each original polynomial with constant coefficient one, the CSV records its first median q, and the three counts I, U, O of roots strictly inside, on, and strictly outside the unit circle, with multiplicity. In particular the closed count is I+U and I+U+O is the genuine signed diameter.

| I−q | Even levels | Odd levels | All levels |
|---:|---:|---:|---:|
| −1 | 6 | 0 | 6 |
| 0 | 15 | 4 | 19 |
| 1 | 161 | 42 | 203 |
| 2 | 236 | 121 | 357 |
| 3 | 94 | 338 | 432 |
| 4 | 0 | 6 | 6 |

The six upper extremizers are 197, 201, 321, 387, 431, 697. The lower extremizers are 2, 4, 30, 40, 42, 74. Thus every odd level in this range has at least its median number of roots inside the disk. These exact small signed offsets exhibit the bounded deviation theorem proved at f16cf6d97c88e7d4b63f0d425d29288a40dfe598. Their displayed extrema are finite-range statements.

## Integer verification

Divide off all factors 1+z and 1+z+z² by exact monic division. If the remaining real rational polynomial f vanished on the unit circle, its reversed polynomial f* would vanish at the same point, by conjugation. For each row Euclidean reduction over the prime indicated in the file certifies gcd(f,f*)=1. Both leading coefficients survive reduction, ruling out a nontrivial common factor over the rationals, hence over the complex numbers. All modular products are exactly representable integers below 2^53. The removed factors account for the entire unit count.

For remaining f of degree d with endpoints a and b, if |a|>|b|, reversal changes the strict interior count to its complement d−I. If |a|<|b| the nonvanishing boundary comparison |a f*|<|b f| implies by Rouché that b f−a f* has the same number of interior roots as f. It has zero constant coefficient and nonzero top coefficient. Divide by z to lower the degree and subtract one from the count. Dividing all coefficients by their integer content never changes roots. Strict comparison succeeds at every nonconstant step for every input, so no perturbation or numerical root finder is needed. The replay checks every CSV entry against the input in the same branch.

From this directory run `node unit-disk-census.cjs`. For example n=197 has (q,I,U,O)=(27,31,0,6); n=40 has (17,16,1,11).
