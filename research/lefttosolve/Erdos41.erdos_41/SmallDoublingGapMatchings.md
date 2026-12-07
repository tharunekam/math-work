# Bounded-doubling difference palettes on an ordinary B₃ set are asymptotically matchings

Let A be any finite or infinite B₃ set in an abelian group, using unordered triples with repetition. Fix K and let S range over symmetric finite sets of m elements with |S+S|≤Km. Join distinct x,y∈A if x−y∈S. Uniformly as m→∞, only o_K(m) edges of this graph share an endpoint with another edge. Consequently its entire nontrivial part, apart from o_K(m) edges, is a matching. The assertion requires neither an order on the group nor a common bound on the diameter of the chosen differences.

## Edge counts and arithmetic relations

Every nonzero directed difference of A determines at most one ordered pair. This follows by padding a pair-sum equality to length three and cancelling. If a,b,c are such nonzero differences and a+b=c, the three directed edges for a,b,−c are balanced at each vertex: the multisets of their heads and tails are equal by B₃. Since none is a loop, they form a directed three-cycle. Hence the first two concatenate in either order.

Put D=(A−A)∩S without zero and C=(A−A)∩(S+S) without zero. Consider role-specific triples a+b=c in D,D,C. For each c there is a unique directed long edge. Its potential middle vertex lies in translates of S at its endpoints. In any translate of S there are O_K(m^(1/3)) members of A: their unordered triple sums with repetition are distinct, and 3S has size ≤K³m by Plünnecke's inequality. Since |C|≤Km the relation count is O_K(m^(4/3)).

Consider the tripartite graph with vertex classes S, 2S and 3S. Put in an edge between the first and second vertices or between the second and third if their difference, directed from the earlier part, belongs to D. Put an edge between the first and third if their directed difference belongs to C. Every triangle determines a label relation and its base point in S, so there are O_K(m^(7/3)) triangles. This is o(N³) for graph order m≤N≤(1+K+K³)m. By the ordinary triangle removal lemma, o_K(m²) edges suffice to destroy all its triangles.

If t rolewise-disjoint label solutions existed, then translating each one by each x∈S would give tm pairwise edge-disjoint triangles of this tripartite graph. For a label solution (a,b,c) the three points are x,x+a,x+c. Distinct solutions have distinct labels in each role, and for one solution each translated edge determines x. Thus t=o_K(m). Take a maximal rolewise-disjoint solution family. Its ≤3t role-labeled differences hit all label solutions and correspond to a set F of o_K(m) actual undirected edges, allowing edges from C among them.

## A sharp elementary graph inequality

In any finite simple graph let E* count edges whose component contains another edge, and let P₂ count unordered pairs of distinct vertices with a common neighbor. Then E*≤2P₂. For each positive-degree vertex x, the number of other vertices reached in two steps is at least the average of deg(y)−1 over its neighbors y, since all those other neighbors of any single y are eligible. Summing gives
```
2P₂ ≥ Σ_{xy edge} [(deg(y)−1)/deg(x) + (deg(x)−1)/deg(y)].
```
An isolated edge contributes zero. If just one endpoint has degree one, a nonisolated edge contributes at least one. With both degrees ≥2, the two degree ratios before subtracting the reciprocal terms sum to at least two, while the two reciprocals sum to at most one. This proves the bound. A path of two edges and a four-cycle both attain it.

Delete F from the original graph to give G'. Whenever two distinct vertices have a common neighbor in G', their closing edge belongs to F by the hitting property. The graph inequality bounds nonisolated edges in G' by 2|F|. An edge newly isolated by the deletions has an endpoint in a deleted original edge; because all newly isolated edges form a matching, there are at most 2|F| of them. There were at most |F| actual original deletions. Hence the original number of nonisolated edges is at most 5|F|=o_K(m). Finiteness causes no issue for infinite A: each nonzero directed label gives one edge.

## Consequences for arbitrary locations and for inverse problems

* A union of a fixed number of progressions of equal stride and length, in any locations, and their negatives has bounded doubling and comparable size. Thus the matching theorem also applies when their centers have no common size bound.
* For any sequence of finite sets of oriented edges on B₃ rows with a positive proportion outside isolated pairs, the signed edge labels have unbounded doubling as their number grows. In particular this applies to the consecutive gaps from unbounded families of disjoint actual three-site paths.
* After deleting o_K(m) labels the remaining signed differences come from disjoint two-site fibres. They have no three nonzero signed contributions summing to zero: such a relation would have to make a directed three-cycle. The analogous assertion for signed relations through h terms holds on a matching of any ordinary B_h row by the forest argument in *ShortForestGapIndependence.md*.

The only graph-removal input is the ordinary triangle removal lemma. The translation construction is related to the group argument of Král’, Serra and Vena, [A combinatorial proof of the Removal Lemma for Groups](https://arxiv.org/abs/0804.4847). A derivation of the sumset growth bound appears in Petridis, [Plünnecke’s Inequality](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/plunneckes-inequality/78A12D5AC65DFC64F3EFE67BF82EEFD3).

This is a difference-graph constraint on the unrestricted Erdős 41 hypothesis. It does not preclude a positive lower cubic density.
