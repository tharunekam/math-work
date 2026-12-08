# Twenty sites in the characteristic-two fifth-root case

Under the same phase specialization as in nineteen-projections.md the two-rare conclusion also holds for twenty sites. Use its joint valuation and its three norm banks. One bank has at least three abundant hues, so it contributes at least 63 unordered pairs. For a tile of size s with t doubled digits the single-bank spectral upper bound is s²/8+s/2+t. If the largest tile has at most 18 sites, the sum of squared sizes is at most 18²+2², and the upper bound over all tiles is at most 61. Therefore there is one tile of size 19 or 20. A possible lone outside site contributes zero edges. At size 19 the required 63 pairs force at least nine doubles, and at size 20 they force at least three. In either case each bank has at most three hues since 20²/8+20<84.

For each of those tile sizes enumerate its occupied and doubled digits. At a doubled digit in a one-hue bank there is at most one occupied neighbor digit: both spokes are exactly equal, so their leading difference vanishes. The unnormalized projection has no zeroes, while the normalized projection has exactly one zero direction. The two-hue tests and the two-double compatibility test are as in the nineteen-site proof.

| Sites in tile | Occupancies with total capacity ≥7 | Passing local observer bounds | Orbit sizes |
|---|---:|---:|---|
| 19 | 0 | 0 | — |
| 20 | 2,128,908 | 180 | 120 and 60 |

The two representatives (C,T) are (4095,255) and (15615,15555). Their lower hue vectors equal their capacities, respectively (2,3,3) and (3,3,2). In each representative a diameter has three distinct neighbor digits in the bank of capacity two. This rules out the unnormalized cases. For each of the three possible nonzero projected differences shared by this bank in the normalized case, the diameter-axis compatibility test has zero assignments for both representatives. This exhausts the possible twenty-site counterexamples with this specialization.

Replay with `node nineteen-projections.mjs 20 19` and `node nineteen-projections.mjs 20 20`; the original nineteen-site replay remains the default. The proof of the valuation and geometry implications is conventional. The calculation uses exact finite arithmetic.
