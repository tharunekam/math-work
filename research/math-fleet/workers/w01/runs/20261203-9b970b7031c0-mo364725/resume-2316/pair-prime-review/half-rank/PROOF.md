# The field rank of a restricted tetrahedral boundary

For a finite vertex set, select any set of triangle rows and any set of tetrahedron columns. Let $B_k$ be the resulting signed incidence matrix over a field $k$, using the increasing-vertex orientation. The Lean declaration `tetrahedron_boundary_half_rank` states

$$
\operatorname{rank}_{\mathbb Q} B_{\mathbb Q}\;\leq\;2\operatorname{rank}_{k} B_k.
$$

The column parameter even permits faces of other sizes. Their restrictions to triangle rows vanish. The theorem permits empty row and column sets and fields of any characteristic.

* `Pivots.lean` defines each entry by casting the original integer coefficient `bd (unitChain t) r`. An entry is nonzero precisely when the column is obtained by adding one vertex to the row. The coefficient squares to one in every field. The triangular independence criterion uses the nonzero coefficient of maximum pivot weight in a putative linear relation.
* `OrderCount.lean` works on the finite set of vertex permutations. A triangle is hit if an available extension vertex precedes its three vertices. Given at least three distinct extensions, match the triangle vertices bijectively to three extensions. Precomposing with the permutation that exchanges the matched pairs maps every order that misses the triangle injectively into orders that hit it. Double counting yields a single order hitting at least half the active rows.
* `Geometry.lean` assigns a hit row any witnessing extension. The resulting column has unit coefficient at its pivot. If it meets a different chosen pivot, the sum of the ordered vertex indices on that pivot is strictly smaller. The triangular criterion gives independence over the given field. Independently, a rationally independent family has at most as many columns as active rows. The proof factors its column map through functions supported there.
* `Core.lean` applies these bounds to any family of rationally independent columns. When a nonempty row has at most two incident columns, delete them all. Its coordinate vanishes on the survivors and is nonzero on a restored column, so restoring the block increases field rank by at least one. Strong induction on the column set accounts for every removed block. With every active degree at least three, the ordering argument applies directly.
* `HalfRank.lean` extracts a rationally independent subset spanning all columns, applies the comparison, and uses monotonicity on restoring the remaining columns. Both sides of the final declaration use mathlib's `Matrix.rank` on actual restrictions of the signed boundary.

This packet formalizes the non-strict, row-restricted tetrahedral estimate in the dimension-three two-prime argument. The two-prime extension theorem has additional steps in the earlier ordinary audit. Integral same-vertex extension remains open.
