# The sharp limiting minimum for all four regular Vega families

For each of the four deletion choices, with index \(i\) tending to infinity, the minimum normalized unordered edge weight of a continuous half tends to \(1/54\). Every finite member of every one of the families has minimum strictly smaller than this number. Thus \(1/54\) is their common sharp supremum. The explicit quadratic formulas for individual positive regular weights are proven exact through index 25 by a separate finite computation.

Let \(a=3i-2\), let \(c,p\) indicate the ground and pole deletions, and write \(K=9a-1-3(c+p)\). The cost \(\beta_i\) normalized by \(K^2\) obeys
\[
\beta_i\ \ge\
\frac{\tfrac32a^2-\tfrac12(15+9(c+p))a}{K^2}.
\]
Together with the strictly sub-\(1/54\) construction in [Regular-all-indices.md](Regular-all-indices.md), this gives the limit. The explicit finite lower can be negative at small indices; those cases have independent exact values.

## The nine-part limiting inequality

Take three ground totals \(x,y,z\in[0,1]\) and six hexagon masses \(h_0,\ldots,h_5\in[0,1]\) with total \(9/2\). Suppose \(x+y+z\le3/2\). Write \((x_0,x_1,x_2)=(x,y,z)\). Then
\[
\min(xy,yz,zx)+
\sum_{j=0}^5h_j h_{j+1\bmod6}+
\sum_{j=0}^5 h_j x_{j\bmod3}\ \ge\ \frac32.
\]
Every permutation of the three ground totals lifts to a dihedral symmetry of the hexagon. Order them as \(0\le x\le y\le z\le1\), giving \(\min(xy,yz,zx)=xy\). For fixed ground masses, the remaining hexagon mass lies in \([3,9/2]\). Two-coordinate concavity permits a minimizing hexagon at a full subset plus one fractional pivot. If three sites are full, the ground total lies in \([1/2,3/2]\); with four full it lies in \([0,1/2]\). Integer-mass hexagons are included at the endpoints.

The larger ordered ground slab is partitioned into five tetrahedra, and the smaller slab is one tetrahedron, all with coordinates in twelfths. For each full subset and outside pivot, the left side minus \(3/2\) is one rational quadratic on its corresponding slab. Every one of the ten homogeneous polarized coefficients on each tetrahedron is nonnegative. The exact check covers \(60\cdot5+30\cdot1=330\) patches and 3,300 signed integer controls. Fifty-two controls vanish. For example a ground block filled to one and hexagon sites 1,2,4 full with half of site 5 gives equality.

The finite verifier also checks that all tetrahedron vertices satisfy the required linear inequalities, that the interiors are pairwise disjoint, and that their volumes sum to the slab volumes. For the ordered cube, the volume below sum \(s\), for \(0\le s\le3/2\), is \((s^3-3(s-1)_+^3)/36\). This follows by inclusion-exclusion on the three coordinate upper bounds and reflection under the six coordinate permutations. The two required slab volumes are \(23/288\) and \(1/288\). Nonnegative polarized coefficients are sufficient because at a point expressed in barycentric coordinates the quadratic is their sum with nonnegative coefficient products.

## Returning to physical graphs without a limiting assumption

In any finite regular weighted graph, a half and its complement have equal unordered energy. Indeed their difference is the weighted degree times the difference in selected mass from one half. Use the complement if needed so that the selected ground mass is at most one half of all ground mass. Divide masses by \(a\), and costs by \(a^2\). The three ground capacities become \(1,1-c/a,1-1/a\), so the ground totals lie in \([0,1]\) and sum to at most \(3/2\).

Every triple of ground positions, one from each block, covers at least one original physical edge. This is immediate from the cyclic index tests \(j_A\le j_B\), \(j_B\le j_C\), \(j_C<j_A\). Summing the products of the three selected masses gives that the actual ground energy is at least \(\min(xy,yz,zx)\). The hexagon cycle and its edges to the ground classes have exactly the costs in the preceding display.

Discard both poles, whose total scaled capacity is \(2/a\). The retained scaled selection falls short of \(9/2\) by at most
\[
\Delta=\frac{1+3(c+p)}{2a}+\frac2a .
\]
It never exceeds \(9/2\). Complete it to \(9/2\) by raising only hexagon coordinates, each up to one. This is possible since the required final exterior mass is at most \(9/2<6\). While adding mass, the marginal contribution at each hexagon coordinate is at most three, from two neighboring hexagon coordinates and its one ground block total. Hence the cost of this completion rises by at most \(3\Delta\). The core triangle lower bound does not change. Applying the limiting inequality and undoing the scaling proves the finite displayed lower bound.

## Direct replays

Run `node verify-regular-limit.mjs` beside `regular-limit-tetrahedra.json`. The full certificate is `regular-limit-controls.json`. The sharper finite arithmetic in [Regular-three-mass-lower.md](Regular-three-mass-lower.md) is reproduced by `node verify-regular-lower-range.mjs`; its complete range result is `regular-lower-range.json`. It independently covers \(82{,}073{,}376\) admissible integer ground-total triples for the 96 variants at \(2\le i\le25\), using lower bounds and explicit physical equality witnesses.
