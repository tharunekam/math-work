# A square count for four-point lines in the real plane

Let S consist of n ≥ 14 distinct points in the real plane, with at most four on a line. Let t₄ count lines through four points. We obtain

    1332 t₄ + 756 ≤ 95 n(n−1).

The leading coefficient 95/1332 equals 1/14 − 1/9324. This is a fixed positive saving. The registered Erdős 101 statement requires a bound at arbitrarily small positive density.

## Arrangement and squares

Dualize S to an arrangement of n distinct projective lines. Write t₂,t₃,t₄ for the numbers of vertices of multiplicities two, three and four. A chamber of j sides contributes j−3 to the total excess D. The cells are polygons with at least three sides: lifting the essential arrangement to the sphere gives pointed convex chambers. Each arrangement line has at least ceil((n−1)/3) ≥ 5 vertices. Indeed each vertex on it accounts for at most three other lines. Counting projective edges, Euler characteristics, and pairs gives

    D = t₂−t₄−3,    F = 1+t₂+2t₃+3t₄,
    n(n−1) = 2t₂+6t₃+12t₄.

Call a triangular face with multiplicities (2,4,4) regular. All other faces are irregular. Each regular triangle belongs to its unique double center. If all four sectors at a double center are regular, their union is a good square. Its four outer vertices are distinct: the two neighboring vertices along either line through the center are distinct, and these two lines meet only at the center. Its boundary consists of four arrangement edges joining quadruple vertices. The two diagonals are arrangement lines through the center. Write G for the number of good squares and U for the number of their boundary sides across which there is no good square. Count sides with their face incidences throughout.

## Why eight frames per square give 8G ≤ 30U

A frame on a good square specifies an east side and one of its two neighboring sides as north. Crossing a side into another good square transports the frame uniquely: the shared side faces the opposite way and the two labeled endpoints agree. This operation is reversible. For a specified side on a specified square there are exactly two frames making it east, and exactly two making it north.

Start at a framed square and grow a four-by-four array of squares. Grow the bottom row eastward. Start each successive row north of the first square in the previous row, then grow it eastward. These are the fifteen edges of a fixed tree. If every transition succeeds the remaining adjacencies agree. To see this, inspect each two-by-two block as its northeast square is installed. The northwest, southwest and southeast squares occupy six consecutive sectors at the common quadruple vertex, two sectors per square. Entering the northeast square from the northwest fills the last two sectors. Its south side and the north side of the southeast square have the same initial vertex and the same edge germ, hence the same full arrangement edge. The frame labels agree there. This proves the assertion by induction, without assuming that the developed patch embeds.

The five horizontal and five vertical chains of square corners lie on arrangement lines. At an internal corner of a chain the two adjacent squares on the same side contribute four of eight sectors; the bounding germs are opposite. At an internal corner, the diagonal germs in opposite squares also lie on a common line. Thus both three-mark diagonal directions of each consecutive three-by-three window give collinear triples. Each row or column chain traverses four arrangement edges in a consistent direction. A line has at least five vertices, so its five marks are distinct. Distinct model rows give distinct lines by their different intersections with one common column; at every crossing the row and column germs are different. The same argument distinguishes the columns.

The homogeneous five-by-five theorem in [ProjectiveFiveRows.lean](deletion/ProjectiveFiveRows.lean) implies that the five distinct rows have a common point. That contradicts the multiplicity cap of four. The elementary coordinate proof is also given in [ELEMENTARY-GRID.md](ELEMENTARY-GRID.md).

Consequently each of the 8G initial frames fails at some transition. Choose its first failed transition in the fixed growth order. Record the tree edge and the exposed side where it fails, retaining the frame on the last good square. For that tree edge the direction is fixed, giving only two possible such frames per exposed side. Given this record the path in the tree to the initial frame reverses uniquely. There are at most 15·2U records and hence 8G ≤ 30U. The count allows distinct model squares to have the same image.

## Counting the exposed sides

Let B be the sum of the side counts of irregular chambers, C their number of double corners, r the number of regular triangles whose center is spoiled (at least one irregular sector), and a the number of double centers with precisely one irregular sector. The regular triangles use one double corner and three sides apiece. Subtracting three times the double-corner count from the side count in the entire arrangement gives

    B + 8D + 24 = 3C + 6t₃.

At a center counted by a, both edges of its unique irregular sector border regular triangles on their other sides, so their other endpoints are quadruple. If this irregular face were triangular, it would itself be (2,4,4). It is therefore a nontriangle and its corner cannot start a double-double side. A spoiled center with z irregular sectors contributes z to C and 4−z to r. For z ≥ 2 this adds at most z to r, while z = 1 adds three. Hence r ≤ C+2a.

Let P be the number of double corners on nontriangles and A the number of double-double side occurrences there. The total side count on nontriangles is at most 4D since j ≤ 4(j−3) for j ≥ 4. Orient each polygon boundary in either direction. Its double-double sides start at distinct double corner occurrences, excluding the a corners just described. Thus A+a ≤ P ≤ 4D.

Across any double-double side of a triangular face lies a nontriangle. In fact, if both neighbors were triangles, their opposite vertices would each be the intersection of the other two lines through the two endpoints. Those lines are distinct. On either such line both neighboring vertices of its double endpoint would then coincide, contrary to the number of vertices on that line. If T₂,T₃ count triangles with two and three double corners respectively, this shows T₂+3T₃ ≤ A. An irregular triangle with exactly one double corner meets a triple vertex. There are at most 6t₃ such faces. Therefore

    C ≤ P + 6t₃ + 2T₂ + 3T₃ ≤ 12D + 6t₃ − 2a.

The number of side occurrences on irregular faces with neither endpoint double is B−2C plus the number of double-double side occurrences, by inclusion-exclusion on the endpoints. That last number is A+T₂+3T₃ ≤ 2A. An exposed good-square side across from an irregular face consumes one such occurrence. If the opposite face is regular, its center must be spoiled, and it consumes that triangle's unique quadruple-to-quadruple side. This proves

    U + 2C + 2a ≤ B + 8D + r.

The irregular face count is (B−D)/3, because all excess is on irregular chambers. Consequently the partition of faces is 3F+D = 12G+3r+B. Combining the preceding bounds gives

    F ≤ (46B−D)/3 −30C +120D −30a +16r
      = 16C +92t₃ −3D −368 −30a +16r
      ≤ 32C +92t₃ −3D −368 +2a
      ≤ 381D +284t₃ −368 −62a.

Since F=4t₄+D+2t₃+4, we obtain 4t₄+372 ≤ 380(D+3t₃). Pair counting now gives 1332t₄+756 ≤ 95n(n−1), as claimed.

## Verification scope

The finite projective incidence obstruction has a kernel-checked formulation over a field. [SquareChambers.lean](SquareChambers.lean) checks the natural-number implications used in the last section against the pinned Lean version. Dualization, the construction and development of the square patch, and the interpretation of the face and seam counts are mathematical arguments in this manuscript. The full bound above and the registered density-zero statement have different verification scopes.
