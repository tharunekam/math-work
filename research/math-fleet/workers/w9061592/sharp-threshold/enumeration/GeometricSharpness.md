# Seven points can avoid a pentagon, and eight can have exactly one

Under the registered conditions—an admissible orientation packet on every ordered quadruple, no four-cap, and no five-cup—eight is the smallest number of points guaranteeing a convex pentagon. At eight points the guarantee of one pentagon is also sharp. The two configurations below have increasing first coordinate and integer coordinates. Every triple in each configuration has nonzero determinant.

| Number of points | Points in increasing x order | Triangular hulls among five-subsets | Quadrilateral hulls | Pentagonal hulls |
|---|---|---:|---:|---:|
| 7 | (0,0), (1,−4), (2,−3), (3,−1), (4,−4), (5,−1), (6,0) | 3 | 18 | 0 |
| 8 | (0,0), (3,14), (5,3), (6,4), (7,1), (8,7), (12,2), (15,2) | 29 | 26 | 1 |

For the eight-point configuration, number the points from 0 through 7. The unique five-subset, **in increasing x order**, is **{0,1,2,3,5}**. Traveling **counterclockwise around its convex hull** gives **0,2,3,5,1**. With labels starting at 1 the same subset is **{1,2,3,4,6}**, and the hull order is **1,3,4,6,2**. At its three interior x positions 1, 2, and 3, the chord orientations are respectively false, true, and true.

In the eight-point example the 56 determinant signs give mask 0xb85ca0bd4ff94c, where an increasing triple i,j,k uses bit binom(k,3)+binom(j,2)+i and a positive determinant sets that bit. Both configurations have minimum absolute determinant one. Direct tests found zero four-caps and zero five-cups in each.

The Lean kernel verified EightSharpness.unique_polygon for the eight-point table. Sharpness.lean records the four-packet condition and the two exclusions. GeometricSharpness.lean contains the explicit determinant–table bridge. The independent integer hull computation in geometric_sharpness.py tests all 56 choices of five points. A second certificate, triangle-obstructions.json, gives 17 strictly positive integer barycentric combinations whose four-point supports occur in all 55 other five-subsets. For example, 162 P₂ = 75 P₀ + 26 P₁ + 61 P₆ puts P₂ strictly inside triangle P₀P₁P₆. The seven-point calculation and all its orientation and hull counts are in ../audit/sharp-seven.json and ../audit/sharp_seven.py.
