# The 32-extra grade on six or more occupied digits

> **Scope correction.** See [EIGHT-DISTANCE-SCOPE-CORRECTION.md](EIGHT-DISTANCE-SCOPE-CORRECTION.md) for the eight-distance hypothesis, the retained t≤23 range, and conservative regrading. Historical aggregate coverage at t≥24 is conditional until the listed inputs have been regraded.

With n=s+32, use the sharp extended profiles from `inner-diameter-cover.mjs`, then `filter-triangle-support-profiles.mjs`. On candidates with a digit of size at least twenty, `outside-pin-bank-caps.mjs` leaves only 40 profiles at s=6 and 40 at s=7. Running `outside-pin-product.mjs` checks 1 050 504 and 5 283 033 normalized weighted placements, respectively, with no survivors. All s≥8 heavy profiles fail the bank-cap bound before the exact pin selection.

The only s≥6 profile between the small marked shapes and the heavy profiles has s=6 and weights (1,1,1,1,15,19). Its 276 inner pairs on at least eight levels leave at most three diameter pairs: each of seven ordinary levels must have at least 39 edges. Removing one endpoint of each diameter edge from the nineteen-site digit must leave at most sixteen sites (the seven-distance maximum). Thus all three diameter edges are in that large digit, and it contains a sixteen-site seven-distance subset. Its seven squared levels are the normalized triangular-lattice palette of the unique sixteen-site model, and give at least 33 occurrences of its shortest value. The fifteen-site digit is diameter-free. It must use the same seven levels; the regular fifteen-gon has a different palette, and every allowed 15-site triangular model has at least 27 occurrences of the shortest. The combined 60 exceeds the individual cap 276−6·39−1=41.

For the six remaining marked shapes the tests are `dense-calibrated-shape-grade.mjs 32 s nonSingletonWeights`, entering the weight multiset specified in the table. Marks lost to the budget of one at s=15 are tested by every admissible exemption. A connected component of the physical frame restrictions has only three possible long-diagonal directions. Different marked rhombi cannot have parallel long diagonals: for equal diameter vectors u and midpoint difference v, the mean of |u+v|² and |u−v|² is D²+|v|²; coincidence of midpoints is impossible for different residue digits, since 2 is a unit. Thus any frame component containing four marked rhombi is impossible. Pairs of marked triangles with ≤4 bank capacity, triangle/rhombus pairs with ≤5, and rhombus pairs with ≤8 supply the frame connections. The latter comes from the earlier full eight-hue elimination.

A bank of capacity six containing a pair of rhombi has their displacement off both principal axes at both rhombi. In special normalized norm classes 2,3 its physical palette is r²(4,9,19,39,49,64)/25 with multiplicities (3,3,4,2,3,1). This shares the first five physical values with the calibrated five-hue triangle/rhombus bank. Thus all these special banks anywhere in the configuration must be one and the same first norm. The independent exact replay `six-hue-rhombus-calibration.mjs` checks 144 charts and 876 832 partitions, retains 896 consistent partitions, 528 row spaces, 48 feasible nonparallel poses and 32 calibrated poses. Ordinary norm classes 1 and 4 contribute eight poses each, special classes contribute sixteen each.

| s | Numbers of digits of weights 2, 3 and 4 | Weighted placements accounted for | Survivors |
|---:|---|---:|---:|
|15|1,11,3|15 380 820|0|
|15|0,13,2|295 785|0|
|16|1,11,3|155 151 360|0|
|16|0,13,2|2 983 680|0|
|17|1,8,5|11 713 141 440|0|
|17|0,10,4|650 730 080|0|

When every extension of a fixed rhombus placement already violates a bank capacity or contains four frame-aligned rhombi, the grade charges the exact binomial number of excluded extensions. This counts all terminal weighted placements without traversing each rejected extension. This completes supports s≥6 in the stable F25 32-extra case. The remaining analysis concerns three-digit profiles and has separate records.
