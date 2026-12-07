# Numerical orbit matrices for every semiregular order-eleven action

The [prefix-canonical matrix enumeration](matrices.mjs) with zero prescribed transversals gives 13,834 orbit matrices up to permutations of the six point orbits and the thirteen block orbits. Exactly 12,009 have no transversal orbit; exactly 1,673 have one. The remaining 152 have at least two and were previously excluded by coordinate tests. The independently marked one-transversal computation reproduces each of the 1,825 matrices with positive transversal count and all strata by point-profile type.

| Number of type A point orbits | Zero transversals | One transversal |
|---:|---:|---:|
| 0 | 2,155 | 565 |
| 1 | 4,443 | 399 |
| 2 | 3,371 | 342 |
| 3 | 1,554 | 230 |
| 4 | 463 | 110 |
| 5 | 7 | 21 |
| 6 | 16 | 6 |

Run `node matrices.mjs 0 AB` and compare the output with [the recorded counts](all-orbit-matrices.json). The seven canonical-prefix counts are 1, 2, 41, 2,205, 49,921, 82,519 and 13,834. These are necessary orbit-incidence conditions. A complete direction design also requires physical coordinates for the 143 blocks.
