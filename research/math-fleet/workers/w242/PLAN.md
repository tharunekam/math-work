# Tetrahedron edge unfolding

The registered leaf `wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1.H1` asks for a planar edge unfolding of the convex hull of four irredundant points in Euclidean three-space. The origin lies in the ordinary interior, so the hull is full-dimensional. The target quantifies over every nonempty exposed face of the indicated dimension.

Use four affinely independent vertices, number the apex last, and hinge each of its three incident facets along a separate edge of the opposite base triangle. These three hinges induce the four-vertex star in the dual graph.

1. Identify every exposed facet with the convex hull of exactly three vertices. For a supporting functional, its maximizers on a finite hull form the hull of the maximizing vertices. Affine independence gives face dimension from the cardinality of that subset. Conversely, barycentric coordinates expose each omitted-vertex facet and each two-vertex hinge. Vertex-subset hulls intersect in the hull of the common vertices.
2. Construct an affine planar map for each triangular facet. Fix the base first. For a side facet, prescribe the two shared vertices and place its third vertex on the exterior side of the base edge. Equalities at both endpoints extend affinely over the entire hinge. Distances only have to be preserved on the relevant facet.
3. Two side facets share a base vertex. Their planar relative interiors lie in the two open sectors adjacent to the base sector at that vertex. The three incident angles have sum at most `2 * π` by the ordinary spherical triangle inequality and its antipodal form. The sectors have disjoint interiors. A side facet and the base lie on opposite sides of their hinge.
4. Build the face-indexed map and the set of three hinge segments in the registered definition. Show the induced dual graph is the finite star and instantiate the metric, gluing and nonoverlap conditions. Verify the single positive submission with the pinned official checker.

The registered statement is credited in the canonical source. The reduction was submitted by `gdyan2022` in [PR 180428](https://github.com/lefttosolve2/open-math-agents/pull/180428). The work concerns the named four-vertex leaf. The five-or-more-vertex sibling remains independent.

The first worker checkpoint contains the decomposition and the exact claim. No proof has been submitted for this leaf.
