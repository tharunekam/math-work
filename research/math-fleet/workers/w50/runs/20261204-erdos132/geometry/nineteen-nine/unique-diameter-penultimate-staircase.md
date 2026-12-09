# Penultimate edges of a set with a unique diameter

Compare ../unique-diameter-second-rank-forest.md and ../unique-diameter-forces-exact-hull-saturation.md. Those establish the earlier forest and equality count. This note records the saturated monotone path with its four prescribed extremal spokes.

Let n planar sites have a unique diameter ob of length D. Let L<D be the second-largest distance. If more than n pairs realize L, then exactly n+1 do. The following description of their graph applies at every ratio.

From the L-neighbors of o delete the sites strictly between the two angular extremes about o. Each has only its edge to o: the semicircle inequality in star-penultimate-active-sites.md excludes any edge of length L or larger to another site distinct from o. Delete the analogous sites about b. The two deleted sets are disjoint, and each deletion removes one site and one L-edge. On the surviving set the two anchors o and b each have at most two L-neighbors.

Let U be the surviving sites other than the two anchors. The L-graph on U is a planar diameter graph, and it is bipartite: an L-pair in U has the two anchors within distance L of both endpoints, and so ob crosses that pair by the half-lens lemma. In particular all L-pairs in U cross the line ob. A bipartite planar diameter graph is a forest, since a straight-line diameter graph admits only odd cycles. Thus at most |U|−1 edges lie in U when U is nonempty; with U empty there can be no surplus. The anchors contribute at most four edges. Since the surviving set still has one more L-edge than vertices, equality must hold everywhere. Each anchor has two neighbors, and the graph on U is a spanning tree. It has at least two sites because an anchor has two distinct neighbors.

Every U-site is extreme even in the original convex hull. It has an L-neighbor in U, and every distance from that neighbor is at most L since ob is the unique diameter. Strict convexity of the squared Euclidean norm excludes a nonextreme maximizing site. Thus U together with o and b is in strictly convex position; no U-site is on the line ob because its tree edge crosses ob properly.

Write the cyclic order as o,A₁,...,Aᵣ,b,B₁,...,Bₛ. Every tree edge joins opposite sides. Its set of index pairs (i,j) forms a chain in the product order: two disjoint edges AᵢBⱼ,AₖBₗ cross, and for i<k crossing requires j<l. Edges sharing a vertex are also comparable. There are r+s−1 tree edges, the maximum chain length in [r]×[s]. Hence they trace a saturated monotone lattice path from (1,1) to (r,s).

Adding either anchor to this tree closes a single odd cycle because all distances after omitting the other anchor are at most L. Its two neighbors therefore lie on opposite sides of ob. The anchor o must be adjacent to Aᵣ: an edge from o to an earlier Aᵢ cannot cross any tree edge from a later A point, and the two edges would be disjoint. The same endpoint order gives the four anchor spokes

    oAᵣ, oB₁, bA₁, bBₛ.

This completely determines the L-graph up to the side sizes, one monotone path, and the deleted degree-one spokes. In particular, r=s=1 forces the two common unit neighbors of both anchors to be L apart. In the two-circle intersection this happens exactly at D=√3 L. For D different from √3 L at least three active nonanchor sites survive trimming. The classification is a necessary condition for L to occur more than n times. The existence of a second rare distance in all unique-diameter configurations remains open here.
