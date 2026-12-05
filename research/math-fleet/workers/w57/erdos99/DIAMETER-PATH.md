# A diameter pair joined by a path of unit contacts

**Theorem.** Let A be a finite subset of the Euclidean plane with attained minimum separation 1. Suppose A has the least diameter among sets of the same cardinality and minimum separation 1. Then there is a path of unit-distance edges in A from one endpoint of a diameter pair to the other. In fact the same conclusion holds for any such configuration satisfying the first-order necessary condition in the canonical R2 reduction.

Write D for the diameter, G for the graph of unit pairs, and E for the set of all endpoints of diametral pairs. The argument uses both the planarity of G and the feasibility of translating its connected components independently to first order.

### Extreme endpoints and noncrossing components

If p,q in A satisfy |p−q|=D, then p uniquely maximizes the linear functional with vector p−q on A. Indeed (x−p)·(p−q)≥0 and x≠p would imply
$$
 |x-q|^2=D^2+2(x-p)\cdot(p-q)+|x-p|^2>D^2 .
$$
Consequently E consists of exposed vertices of the convex hull. For collinear A, only its two extreme points are in E and they can be ordered directly for the separation argument below. Otherwise take the cyclic order of E along the hull boundary. No three members of E are collinear.

The straight-line realizations of distinct components of G are disjoint. The interior of a unit edge contains no other site, by separation. Two unit segments with disjoint endpoints cannot cross: if their meeting point is in the interiors, choose the nearer endpoint on each segment. Their distance is strictly below 1 for noncollinear intersecting segments, by the strict triangle inequality. Collinear overlapping segments would have an endpoint in an interior or coincident endpoints. This also follows from the canonical R2 theorem on unit-segment disjointness.

Partition E according to its contact components. Its blocks do not alternate: there cannot be four vertices a,b,c,d in that cyclic order with a and c in one block and b and d in another. Otherwise disjoint polygonal paths in the hull would connect a to c and b to d. To see why this is impossible, perturb the interior vertices of these paths by arbitrarily small amounts into the interior of the convex hull so that no three of the vertices are collinear. Disjoint compact paths have positive separation, so the perturbed paths are still disjoint. The endpoints stay fixed. For two such polygonal paths, count their segment crossings modulo 2. Replacing two successive segments of the first path by the straight shortcut does not change the parity: the three segments bound a triangle, each of b and d is outside it because it is an exposed hull point, and the second path crosses its boundary an even number of times. Repeating this shortening in both paths reduces them to the crossing diagonals ac and bd of the convex quadrilateral. Their crossing count is odd, a contradiction. In this argument a zero-length shortcut can be discarded; simple paths suffice throughout.

### A separating sequence of contact components

Every noncrossing partition of a finite cyclically ordered set with at least two blocks has an interval block. For an elementary proof, cut the cyclic order at any gap, order it linearly, and select a block with the smallest span between its first and last elements. Any point between two successive members of the selected block belongs to a block contained strictly in that gap: a member outside the gap would alternate with the chosen two. The smaller span is impossible. Thus the selected block is consecutive. Removing it preserves noncrossing for the induced order on the remaining vertices.

Repeat until only one block remains. For each earlier block, a line strictly separates its endpoints from all later endpoints. For at least three remaining vertices in convex position, take the line through interior points of the two boundary edges separating the block from its complement in their convex hull. Both sets lie in the respective open half-planes. In the two-vertex case use a perpendicular bisector. Therefore one can choose a vector e_i so that every p in block i and q in a later block satisfy (p−q)·e_i>0.

### Contracting every diameter chord between components

Assume, to the contrary, that every diameter pair joins different components. Give the last block translation velocity zero. Working backwards, once all velocities v_j for later blocks are chosen, assign block i the velocity −M_i e_i. Each diameter chord from p in i to q in a later block then satisfies
$$
 (p-q)\cdot(v_i-v_j)
   =-M_i(p-q)\cdot e_i-(p-q)\cdot v_j<0
$$
for sufficiently large positive M_i. Finiteness permits one choice for all such chords. Earlier assignments do not change velocities at later blocks. Extend each velocity constantly to the entire corresponding contact component and choose zero on components disjoint from E. Every unit edge now has zero first variation and every diameter chord has strictly negative first variation. This contradicts the canonical first-order necessary condition for a minimizer. Under the contrary assumption there are at least two blocks, since a diameter pair exists and D≥1. This proves the theorem.

In particular, a minimizing configuration has a component containing a simple unit path with at least ⌈D⌉ edges and at least ⌈D⌉+1 distinct vertices. The path length bounds D by the ordinary triangle inequality. The theorem identifies actual endpoints realizing the diameter. The remaining Erdős 99 hypothesis would have to force an exact unit equilateral triangle. A regular odd unit polygon with a triangle-free core already has the path established here, showing why this condition alone is insufficient.

[Canonical first-order and planarity lemmas](https://github.com/lefttosolve2/open-math-agents/blob/08673a086d873c7356819d670227d6bc3c7516d8/reductions/Erdos99.erdos_99.R2.lean)

## A unique diameter-spanning component and a connected skeleton

There is **exactly one** contact component B containing the endpoints of some diameter pair. Existence was proved above. For uniqueness, two diameter chords without a shared endpoint must cross. Their four endpoints are exposed vertices. If the chords were opposite sides of their convex quadrilateral, the sum of its two diagonals would strictly exceed the sum of those opposite sides: split the diagonals at their intersection and use the strict triangle inequality twice. This would make their sum exceed 2D. The endpoints of disjoint diameter edges thus alternate in hull order, so they cannot belong in pairs to two different unit-contact components. Diameter edges sharing an endpoint automatically give the same component.

There is a small perturbation of A, preserving D, cardinality, unit separation and its unit-contact graph, after which **all** diameter pairs have both endpoints in B. Use the same order and backward velocity assignments, imposing strict contraction only on diameter pairs *between* contact components. Each within-component pair keeps its entire distance under the motion p↦p+tv(C). The squared distance for each cross-component diameter pair has strictly negative derivative at t=0, hence drops for small positive t. Every cross-component distance was strictly greater than 1 initially. Distances originally strictly below D stay so for sufficiently small t, by finiteness. The diameter persists on an internal edge of B, and the entire unit graph is preserved.

Next hold B fixed and expand all other points about the origin by the same factor 1+ε. At the start of this second motion, every pair involving a point outside B is strictly below D, and every pair from B to its complement is strictly above 1. These finitely many strict inequalities persist for small ε>0. Distances within the complement increase strictly. Consequently the new configuration is still a global minimizer and all its unit edges now lie in B. The set of all their endpoints is precisely B, since B already contains a nontrivial unit path joining diameter endpoints. No new unit edges are created, so triangle-freeness is preserved whenever A was triangle-free.

In particular, suppose A is a triangle-free diameter minimizer with the *fewest unit pairs* among all triangle-free minimizers of its cardinality. Then the graph on its non-isolated sites, using **only unit edges**, is connected. Indeed an edge in a component outside B would have been removed by the perturbation while preserving triangle-freeness. The claimed minimality would fail. This concerns the graph of unit edges themselves, even before performing the perturbation.

The contact-minimal connectedness conclusion is already formalized as `E99.Skeleton.skeleton_connected` by the FP19 workstream. Its proof uses Naveen Stewart’s previously formalized release-direction theorem for disconnected unit graphs. The argument above also treats minimizers with an arbitrary number of unit contacts and gives a simultaneous way to shorten every diameter pair lying between different components. [Prior connectedness and attribution](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/logs/E-27.md) [Stewart’s separation theorem in the pinned adaptation](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/SRC/SkeletonChain/SkeletonRelease.lean)

This restricts how the unit components of a putative counterexample can be distributed. A connected ring of unit distances with isolated interior sites still satisfies this restriction. Bounding those isolated sites in a true global minimizer remains open.
