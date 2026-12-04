# Six determinant identities cover the ten-column chart

Write a=δ₁, b=δ₂, c=δ₃, s=δ₅, u=−δ₆, v=−δ₇, w=δ₈ and z=δ₉. The variables a, b, u, v, w, z are bits, c is 0, 1 or 2, and s is 1 or 2. The two forced-tetrahedron alternatives are v≠w with b+v+w=s, or u≠z with a+u+z=s. The table uses increasing, zero-based column indices. Expanding each actual determinant along its fourth row gives its linear form.

| Columns | Determinant |
|---|---|
| 1, 3, 7, 8 | −2a−2c+3v+3w |
| 2, 3, 6, 9 | 6b+2c−5u−5z |
| 3, 5, 6, 7 | 6c−4s+3u−3v |
| 3, 5, 8, 9 | 6c−4s−3w+3z |
| 4, 5, 6, 8 | 2s−3(u+w) |
| 4, 5, 7, 9 | 2s−3(v+z) |

If u and w differ, the fifth determinant is 2s−3, a unit. If v and z differ, the sixth has this value. Thus suppose u=w and v=z. Either tetrahedron alternative now gives u+v=1, and at least one of a and b is s−1. The third and fourth determinants are 6c−4s±3 in some order. At least one is a unit for (s,c) equal to (1,0), (1,1), (2,1), or (2,2). In the other two cases the first and second become 3−2a−2c and 6b+2c−5. At (1,2), either a=0 or b=0 supplies determinant −1. At (2,0), either a=1 or b=1 supplies determinant 1. This proves the finite determinant assertion. Its geometric input is the stated literal chart with the two indicated tetrahedron alternatives.
