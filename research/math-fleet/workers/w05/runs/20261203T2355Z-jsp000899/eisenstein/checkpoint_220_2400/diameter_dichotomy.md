# Diameter graphs when n=16 and at most seven distances are available

Under the hypotheses and the four-vertex-cover lower bound of odd_polygon_extension.md, let G join pairs at the diameter. Then either G has a matching of four edges, or its nonisolated vertices induce exactly a 7-cycle.

## Geometric facts

Every diameter endpoint is an extreme point: project onto the oriented diameter direction. Its projection is strictly greater than that of every other point except itself at the high end, since all points are within the diameter distance of the low end. In particular any four distinct diameter endpoints are the vertices of a strictly convex quadrilateral.

Two diameter edges with disjoint endpoints cross. Otherwise they are opposite sides of that quadrilateral, each of length D. The sum of the diagonals exceeds the sum of those two opposite sides by two strict triangle inequalities at the diagonals' interior intersection. This is impossible since each diagonal has length at most D.

Every cycle of G is odd. For a cycle v₀,v₁,…,v_(m−1),v₀ with m≥4, draw the line through v₀v₁. The segments v₁v₂ and v_(m−1)v₀ are vertex-disjoint diameters and cross, so v₂ and v_(m−1) must be on the same side of this line. Each intermediate cycle edge vᵢv_(i+1), 2≤i≤m−2, crosses v₀v₁, so the side alternates at each of m−3 steps. Therefore m−3 is even.

Every edge touches a vertex of any odd cycle C. Otherwise, its supporting line crosses every cycle edge strictly in the interior. The no-three-collinear hypothesis prevents any cycle vertex on that line, so the line would separate consecutive cycle vertices into opposite half-planes all the way around an odd cycle. This is impossible. In particular a triangle's vertices would form a cover of size three, so G is triangle-free.

## Matching dichotomy

Suppose that G has no matching of four edges. If it were bipartite, König's vertex-cover theorem would give a vertex cover of size at most three, a contradiction. Fix an odd cycle C. Its length is either five or seven, because a longer odd cycle has a four-edge matching and a triangle is already excluded.

There are no chords of C. A chord together with the two paths between its endpoints in C would create cycles of opposite parity. There is no outside vertex adjacent to two cycle vertices, since the length-two path through that vertex likewise closes one of the two paths in C to an even cycle. Every edge touches C, so all other edges are single leaves attached to C, with further isolated vertices allowed.

If C is a 7-cycle, any leaf together with three disjoint edges in the six-vertex path remaining after removing its cycle neighbor gives a four-matching. Hence there are no leaves.

If C is a 5-cycle, let S be the cycle vertices carrying leaves. If the complement of S on C contains two nonadjacent vertices, the other three vertices of C cover the cycle and all leaf edges. Thus the complement induces a clique. If |S|≥4, choose one leaf from each of four distinct vertices in S. If |S|=3, the two remaining vertices are adjacent and their edge, together with one leaf edge for each member of S, is a four-matching. A clique of a 5-cycle has at most two vertices, so these exhaust the possibilities. This eliminates the 5-cycle case and proves the dichotomy.

No regularity is asserted for the seven points in the possible 7-cycle. The result restricts the first unresolved cardinality and does not establish the conjecture at that cardinality or beyond.
