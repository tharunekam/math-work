# The five remaining four-anchor shapes

Once four sites avoid the unique rare distance, the 64 labeled patterns for their six squared distances fall into only six possible classes under renumbering. The ratio-two class is excluded in Lean by `ratio_two_seven_impossible`. The remaining finite task can be organized around the five rows below.

Bits in each mask correspond in order to pairs 01, 02, 03, 12, 13, 23. A one denotes the larger squared length x and a zero denotes 1.

| Squared ratio x | Canonical mask | Graph of the long edges | Number of labeled masks |
| --- | --- | --- | ---: |
| 3 | 000001 | One edge | 6 |
| 3 | 000111 | Triangle | 4 |
| 2+√3 | 000011 | Two edges sharing a vertex | 12 |
| 2+√3 | 001111 | Complement of two edges sharing a vertex | 12 |
| (3+√5)/2 | 001101 | Path through all four sites | 12 |

The excluded square has mask 001100, whose long graph is a perfect matching, with three labelings. The table records necessary anchor possibilities. It makes no assertion that any pattern extends to seven sites satisfying the frequency thresholds.

The [enumerator](anchor_orbits.py) substitutes 1 or x into the planar Gram determinant and reduces the resulting polynomial modulo the relevant minimal polynomial. The calculation is over the rationals, including for the two irrational values of x. For each vanishing determinant it tries the 24 permutations of four vertices and selects the lexicographically least string. Its exact [output](anchor-orbits.txt) lists the multiplicities. All 64 masks are covered for each of the four possible ratios.

ThreePattern.lean checks the ten ratio-three masks. QuadraticShapes.lean identifies the vanishing factors at each irrational root. QuadraticMasks.lean checks an explicit permutation for every surviving irrational mask, and RemainingAnchors.lean connects those permutations directly to the vanishing determinant. Representatives may then be fixed throughout the four-anchor extension calculation. At x=3 the regular hexagon with its center can satisfy geometric tests, so the frequency test must also be used.
