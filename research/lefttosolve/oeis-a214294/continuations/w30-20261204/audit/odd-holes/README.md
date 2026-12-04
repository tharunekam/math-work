# Odd-hole inequalities for the 33-square fixed-hole relaxation

The fourteen holes in the frozen q3443 example admit a second fractional packing of total weight 215 that satisfies every induced odd-cycle inequality of length at least five. Its 488 positive half-turn orbits assign weights to 976 of the 3,844 placements. Each of the 1,075 nonhole cells receives weight exactly one. This point violates 124 conflict triangles. The result isolates the strength of the induced odd-hole constraints when clique inequalities have not been imposed. It supplies no integral packing or lower bound on the number of tiles in an integral packing.

The exact replacement is [fractional.json](fractional.json), SHA-256 `5ee7f33fb091a732a1829ae872da9ea0f732a371dbaba5f5e6356e9216a90a2e` over 25,902 bytes. Coordinates, orientations and the fourteen holes follow the earlier certificate, whose SHA-256 is `2c570fe5bf9888a380531e42812ed33ed643ac04cdbb683fd2159694e564d8d9`. [Earlier fixed-hole certificate](https://github.com/tharunekam/math-work/blob/7fc9dde747b027022279bf0eb446325cfe9400be/research/lefttosolve/oeis-a214294/continuations/w30-20261204/audit/coloring/fractional.json)

## An explicit five-cycle separating the earlier point

For a placement `(r,c,a,b)`, its horizontal arm occupies row `r+a` and its vertical arm column `c+b` in its anchored 3-by-3 box. In cyclic order the five anchors are

    (0,23,2,0)  (0,24,0,0)  (0,24,0,2)  (2,26,2,0)  (1,25,2,0).

The consecutive pairs share, respectively, cells `(2,24)`, `(0,24)`, `(2,26)`, `(3,26)`, `(2,25)`. The five nonconsecutive pairs are disjoint. In every integral packing the five indicators sum to at most two. Summing the five edge inequalities shows that twice their sum is at most five. Integrality gives the bound. The earlier witness gives numerator `10311159897914600833053415943973789991334` over denominator `4932788298269483537683340421464696409928`. The excess over two has numerator `445583301375633757686735101044397171478`. There are exactly six violated induced five-cycles in that point, and no violated longer induced odd cycle. Its 172 violated triangles are counted separately.

## Exact separation for every cycle length

Let `D` be the denominator, and let `x[u]` be the integer numerator at placement `u`. Two overlapping placements satisfy `x[u]+x[v] <= D` because the total coverage of any common cell is at most `D` and weights are nonnegative. If a cycle of length `2k+1` includes a zero-weight placement, deleting it gives an even path whose consecutive disjoint pairs each have total weight at most `D`. Such a cycle cannot violate the bound `kD`.

On the positive-support conflict graph assign an edge slack `D-x[u]-x[v]`. Its sum around a cycle of length `2k+1` is `(2k+1)D-2 sum(x)`. A cycle violates its inequality exactly when its total slack is strictly less than `D`. Every prefix of a violating cycle therefore has slack below `D`. The verifier grows paths from their least-index vertex, prohibits edges back to internal path vertices, and examines a cycle as soon as the next neighbor also touches its start. Both orientations represent the same cycle, so only one is counted. There is no maximum-length cutoff. A chord to an internal vertex excludes the path from the induced-cycle search. The test records triangles without treating them as odd holes.

The replacement has 6,850 positive-support conflict edges. The corresponding search explored 976, 6,850, 8,195, 5,526, 2,234, 662, 210, 71, 9 and 2 prefixes of lengths one through ten. It found no violated induced odd hole. An independently implemented enumerator used pairwise geometric intersections and explicit checks against the entire path; it returned the same counts for both points. Chorded cycles may still be violated because the replacement violates triangles. Any chorded odd-cycle inequality follows by retaining its odd subcycle on one side of the chord and pairing the remaining even path along conflict edges.

## Reproduction

    python3 -I verify_odd_holes.py fractional.json --require-no-odd-holes

For comparison, pass the earlier certificate without the final flag. The verifier uses only integer arithmetic and standard Python. The exact replacement denominator is `885296710771942597062785528619823163550`. To find this point, an LP imposed the same cell equations and generated violated length-5, 7 and 9 orbit cuts. Six more separation rounds produced a candidate on 488 orbit columns. A full-rank subsystem on those columns was solved using modular elimination modulo 65521 and rational reconstruction from 20 lifting stages. The integer verifier checks the finished point directly, independently of the floating-point LP or the reconstruction procedure.
