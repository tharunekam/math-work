# Regular graphs on a truncated prime square

Let p be an odd prime and k an even integer at least 2. For every n with
(k+1)p ≤ n ≤ p², there is a simple k-regular graph on n vertices in which
two distinct vertices have at most one common neighbor.

Write n=tp+r with 0≤r<p, so k+1≤t≤p. For r=0 take t different class
labels in F_p and the k-regular circulant on those t classes. Replace each
class i with its p fiber labels x. Join (i,x) to (j,y) along a class edge
precisely when x+y=ij in F_p. Each class edge gives a perfect matching, so
this graph has degree k. Two distinct fibers in one class cannot have a
common neighbor. For distinct class labels i,j, common neighbors of classes
a,b would imply (i−j)(a−b)=0. Thus a=b, and the matched fiber label is unique.

Suppose r>0. Now t≤p−1 and k≤p−3. Inversion on the nonzero field elements
has exactly two fixed elements, 1 and −1, and (p−3)/2 disjoint two-element
orbits. Choose k/2 such orbits. In the ordering of the t full classes, assign
their labels to consecutive pairs of positions 0,1 through k−2,k−1. Fill
the remaining positions with unused nonzero labels. The circulant joining
positions at offsets ±1 through ±k/2 contains every chosen inverse pair.

Reserve class 0 for the last r vertices. The reflection σ(s)=−1−s has one
fixed point and (p−1)/2 transpositions. Choose a σ-invariant subset T of
size r, using r/2 transpositions and, when r is odd, the fixed point. Keep
the vertices (0,s) for s in T. For each s join (0,s) to (i,−s) for precisely
the k class labels in the chosen inverse pairs. All new edges still obey the
fiber equation. Each partial vertex has exactly k neighbors.

For every chosen class pair {i,j}, orient it once. For each s in T delete
the full-class edge (i,−s)–(j,−σ(s)). This edge exists because ij=1 and
−s−σ(s)=1. On each end of the class pair these edges cover exactly the
vertices which gained an edge. The labels in T are distinct and σ permutes
T, so the deletion removes exactly one old edge at each such vertex. Every
full vertex again has degree k. The whole construction uses a subgraph of
the prime fiber graph, so the common-neighbor bound continues to hold.

The construction permits a choice of the partial fibers. The regularity
argument uses their invariance under σ. For arbitrary partial fibers the
separate minimum-degree truncation theorem applies.
