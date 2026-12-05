# Vertex colorings that survive the matching and low-order moment tests

Fix clique rank r and two edge-color clique families F,H in an actual graph. A successful vertex-cover condition means that every assignment of binary vertex colors produces a vertex-monochromatic member of F and a vertex-monochromatic member of H. Write X,Y for their witness counts under uniform free vertex colors after a prescribed partial assignment.

## Why untouched cliques make the conditional moments pass

Write X=X₀+X₁ and Y=Y₀+Y₁, where the subfamilies counted by X₀,Y₀ have no pinned vertices. Flipping every free vertex bit preserves each unpinned clique's monochromaticity indicator. Its conditional expectation is therefore the same on both sides of any one free coordinate. Opposite edge-color cliques share at most one vertex, so their entire covariance is the sum of their one-coordinate covariance contributions. Consequently X₀ is uncorrelated with Y and X₁ is uncorrelated with Y₀. For a=EX₀, b=EY₀, c=EX₁, d=EY₁, expansion gives

    E[(X−1)(Y−1)] = (a−1)(b−1)+(a−1)d+c(b−1)+E[X₁Y₁].

If a,b≥1, each term on the right is nonnegative. Both full means are also at least one. For a uniform family of r-sets the sufficient threshold is exactly 2^(r−1) untouched distinct cliques in each color. More cliques meeting the pins can be present in arbitrary numbers. The strict Lean module RamseyFreeCliqueCovariance.lean proves the zero child differences and conditional factorization; RamseyLowPinBarrier.lean proves the cleared-integer form of the displayed implication and the sufficient threshold in terms of the unpinned-family sizes.

## An exact-scale construction

Let u≥6, r=u+1, and start with a maximum graph avoiding both edge-color K_u's. It has R(u,u)−1 vertices and contains a K_(u−1) of each color: attaching a new vertex with all its edges in that color forces such a clique in its neighborhood. The two selected cliques overlap in at most one vertex. Keep disjoint sets A and B of u−2 vertices from the red and blue cliques respectively.

Replace each vertex of A by two copies joined by a blue edge, each vertex of B by two copies joined by a red edge, and every other vertex by a single copy. Give edges between different original vertices their original colors. Every red clique projects to a red clique in the original graph. The only possible repeated original vertices are in B, and two distinct members of B cannot appear in this red clique. Thus there is at most one repetition, and the red clique has order at most u. The same argument with A bounds blue cliques by u. The expanded graph has R(u,u)−1+2(u−2) vertices and avoids both K_r's.

Take two disjoint copies of the expanded graph. Color all cross edges between the two copies of doubled A red, and all cross edges between the two copies of doubled B blue. These rectangles are disjoint. The remaining cross edges may have any colors. In each edge color the full graph avoids K_(2r−1), since such a clique would use at least r vertices from one of the two halves. Coloring the vertices by their half gives zero red-family and zero blue-family witnesses of rank r. The order of this graph is

    2(R(u,u)−1)+4(u−2).

For each edge color the selected groups across the two halves provide h=2(u−2) two-vertex classes. Any choice of one representative per class is a clique of that color, as every edge joining distinct classes has that color.

## Uniformity over all matched vertex-color constraints

Fix any vertex matching M. Add the internal edges of the h selected two-vertex classes to the matching restricted to those 2h vertices. The union of the two matchings consists of alternating paths, even alternating cycles and isolated/common edges. It is bipartite. Either side of a proper coloring selects one endpoint of every internal class edge and never both ends of an edge of M. Thus the selected h representatives form a color clique that is transversal to M. Equivalently, Hall's condition follows since 2j endpoints of j classes occupy at least j blocks of M, counting unmatched vertices as singleton blocks.

This works for each color and for every matching. One may arrange the representative choices for both colors simultaneously because their selected classes are disjoint. If q vertex colors are specified consistently with the matching, discarding each matching block containing a specified vertex removes at most q representatives in either color. Every r-subset of the remaining h−q vertices is a genuine clique on distinct free blocks. It therefore has monochromatic probability 2^(1−r) under independent random orientations of the matched edges and independent random colors on unmatched vertices. In each color the matching first moment is at least 2^(1−r) binom(h−q,r). The ordinary independent-vertex conditional test also passes in both colors, including its centered-product test, whenever this binomial coefficient is at least 2^(r−1). The claim under matching constraints is for the two marginal tests; the centered-product calculation above uses independent unpinned vertex coordinates.

For u=6t, r=6t+1 and q≤3t−5, h−q≥9t+1. Choose one fixed extra representative and six representatives from each of t disjoint nine-sets. These choices give 84^t distinct r-cliques and 84^t≥64^t=2^(r−1). Hence the graph passes the simultaneous necessary tests at unbounded ranks, through almost half the clique rank in pinned vertices. A complete vertex coloring of the same graph still avoids any vertex-monochromatic r-clique in either graph color. The argument proves a limitation of the census and conditional tests at the stated finite orders. An estimate near the actual threshold R(2r−1,2r−1) or a comparison forcing convergence of the diagonal Ramsey exponential root remains open.
