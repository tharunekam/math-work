# Eight full-support large lines force a six-clique

Let the eight large lines of a linear family on thirteen points have at least three points each, with total pair loss at most 23. Let G be their intersection graph. If its large lines cannot be colored with five colors and their union contains all thirteen points, then six large lines are pairwise intersecting.

The insight concerns the eight-line part of W9061633's registered Erdős 19 full-support remainder. The general enumeration in W9061633 commit 8d9a95eff62fea137dcebf6e46c5af4256911de2 found this property in all 239 surviving rank-eight models. The argument below derives it without any assumption that the census exhausted the geometries.

## The eight-vertex graph dichotomy

Let H be the complement of G. If H has three disjoint edges, their endpoints form three classes and the remaining two vertices singleton classes, a five-coloring of G. A triangle and a disjoint edge, or a clique of size four, also give five-colorings. Thus H has none of these configurations. If H has a vertex cover of size at most two, the other six vertices form a clique in G.

Suppose H has no cover of size two. If H has a triangle with vertices a,b,c, there are no edges among its five outside vertices. Each triangle vertex needs an outside neighbor, since otherwise the other two vertices would cover H. An outside neighbor x cannot be adjacent to both a and b. The triangle abx would force every outside neighbor of c to equal x, and then abcx would be a four-clique. Each outside vertex therefore meets at most one triangle vertex. Choosing an outside neighbor for each gives three disjoint edges, a contradiction.

It follows that H is triangle-free. If it were bipartite, König's matching-cover theorem would supply a cover of size at most two. A shortest odd cycle therefore has length at least five and at most five, since length at least seven supplies three disjoint edges. A chord of this five-cycle would give a triangle. An edge from the cycle to a new vertex, together with a matching of the four remaining cycle vertices, would give three disjoint edges. An edge between two new vertices also gives three. Hence H consists of a five-cycle and three isolated vertices. Its complement G is the join of a triangle and a five-cycle (the complement of a five-cycle is a five-cycle).

## Why the exceptional intersection graph cannot have full support

Call the three universal lines hubs and order the five remaining lines in rim-cycle order. The five rim edges give five different point intersections. Distinctness follows from the absence of a rim triangle and pairwise linearity. If the rim lines have a total of R incidences, their union has R−5 points. Each hub meets all five rim lines. Each point on it is on at most two rim lines, so at least three of its points are in the rim union. If the three hubs have H incidences, at most H−9 additional points appear. The total support is therefore at most R+H−14.

Every large line has size s≥3 and contributes loss binom(s,2)−1≥2+3(s−3). Hence 16+3(S−24)≤23 for S=R+H, giving S≤26. The support has at most twelve points, contrary to the required thirteen.

## Independent labeled geometry replay

The accompanying standard JavaScript enumerates all point cliques accounting for every edge of the exceptional intersection graph exactly once. Distinct points with only one incident large line can be added after covering the edges. For each clique cover, the checker enumerates all line sizes from three through five that obey the exact pair loss budget. It checks only this single exceptional graph. It uses no census representatives, external graph generator, or general graph-coloring solver.

There are 23 graph edges and 79 admissible point cliques with two or more lines. The deterministic minimum-column recursion visits 19,644 nodes and reaches 3,775 complete clique partitions with block degree at most five. Of these, 30 permit support ten and 30 permit support eleven. None permits support twelve or thirteen. This sharper computational bound is supplementary to the analytical bound of twelve above.

The six-clique conclusion does not on its own color the completed family. It gives a structural reduction for generating or proving the 239 rank-eight colorings. The worker's original sources and active claims are preserved.
