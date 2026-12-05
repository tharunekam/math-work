# Greedy independent layers and cyclic matching covers

Auxiliary deterministic result for the unfinished exact Erdős 165 root. The Hall matching argument is standard; this is its application to the deletion-critical regime and simultaneous outside-edge interactions. No priority or prize claim.

## Finite greedy-layer theorem

Let H be any finite simple graph, W its vertex set, Z a forbidden vertex set, and S a maximum independent set disjoint from Z. Start with A_0=S in H-Z and successively choose A_i to be a maximum independent set of H-(Z union A_0 union ... union A_{i-1}). Write a_i=|A_i|; these form a nonincreasing sequence. Empty layers are allowed.

For every i<j there is a matching of actual H-edges from A_j into A_i covering all of A_j. Indeed, for any X subset of A_j let P=N(X) intersect A_i. Both X and A_i are in the induced residual graph at stage i; (A_i-P) union X is independent. By maximal cardinality, |X|<=|P|. Hall's theorem gives the matching. This is simultaneous in the sense that any chosen matchings for distinct pairs of layers can be retained: the layers are disjoint and each matching uses a different unordered pair of layers.

Choose any q>=3 of the layers, in increasing index order, and rename them B_0,...,B_{q-1}, with sizes b_0>=...>=b_{q-1}. Choose covering matchings between consecutive layers B_i,B_{i+1} and between B_0,B_{q-1}. Take the graph K on the union of these layers with exactly these chosen edges. This is a subgraph of H, not necessarily an induced subgraph. Each vertex has at most one edge to either cyclically adjacent layer, hence has degree at most two. Every component is a path (including an isolated vertex) or a cycle. Every cycle follows the cyclic order of layer indices, in one of its two directions: at an internal vertex the edge back to the preceding layer is unique, and the other edge goes to the next layer. Thus every cycle length is a multiple of q; if q=3 and H is triangle-free, it is a multiple of three at least six.

There are precisely sum_i b_i vertices and sum_{i=1}^{q-1} b_i + b_{q-1} edges in K. In a finite graph of maximum degree two, each path component contributes one to the difference of vertex and edge counts, and each cycle contributes zero. Consequently K has EXACTLY b_0-b_{q-1} path components, counting isolated vertices. This is independent of the choices of the pairwise matchings. In particular, for every integer L>=1, at most (L-1)(b_0-b_{q-1}) vertices lie in path components of fewer than L vertices. The same holds for the number of reference vertices on such paths.

For q=3, write A,B,C for the three layers and f:B->A, g:C->A, h:C->B for covering injections. The overlap of the images of f,g has size at least |B|+|C|-|A|. Its matched pairs of outside vertices share a reference neighbor in A and hence are NONedges of H when H is triangle-free. Meanwhile h yields |C| actual cross edges between those same outside layers. The two matchings in the abstract B-C bipartite graph are edge-disjoint: for every x in C, f(h(x)) != g(x), since equality would give a triangle. Thus the collision and conflict matchings coexist in the same outside layers with large ranks; one may not regard their interactions as independent or discard the outside-edge matching.

## Deletion-critical consequences

Use the setting of CriticalSubgraph.md: fixed c>1/2, f(t)=c t^2/log(t) for t>=3 (increasing extension below), a=alpha(H)->infinity, and |D|>=f(a)-f(alpha(H-D)) for every deletion D. For any Z disjoint from S and any q>=3 with |Z|+(q-1)a=o(a^2/log a), all q greedy layers exist and satisfy

    a-a_{q-1} <= (1/(2c)+o(1)) (|Z|+(q-1)a) log(a)/a = o(a).

To prove this apply the deletion comparison to Z union A_0 union ... union A_{q-2}, of size at most |Z|+(q-1)a. The difference f(a)-f(a_{q-1}) is o(f(a)), forcing a_{q-1}/a -> 1 by monotonicity and the explicit formula for f. The derivative on [a_{q-1},a] is uniformly (2c+o(1))a/log(a); the asserted bound follows by integration. The error is uniform whenever the stated little-o assumption holds. The previous ranks lie between a_{q-1} and a.

Applying the finite theorem to all q layers constructs q(a-o(a)) vertices in a maximum-degree-two subgraph having only o(a) path components. Its cycles have length divisible by q. If q is fixed and |Z|=O(a), the path component count is O(log a); for any L=o(a/log a), all but o(a) selected vertices lie in cycles or paths of order at least L. In particular for q=3 and Z empty, a-a_2 <= (1/c+o(1)) log a. The actual outside-edge matching between the two later layers has a-O(log a) edges, while the nonedge collision matching has at least a-O(log a) edges. These conclusions hold for every maximum S and uniformly for every allowed forbidden set Z. No claim that the selected edges form an induced subgraph is made.

If q tends to infinity with q log(a)=o(a) and |Z|=o(a^2/log a), all but o(qa) selected vertices are on cycles or paths of at least q vertices (use L=q and the o(a) path count). This supplies a flexible multi-layer interaction constraint beyond the single-reference separator estimates, not a contradiction: additional H-edges outside K may be essential and can drastically change independence. It remains to use those additional edges and simultaneous Hall constraints to improve the upper constant, rather than treating the selected matchings as all edges.

## Formal and audit scope

GreedyLayerMatching.lean is a standalone candidate formalizing the finite residual Hall theorem, the simultaneous triple matchings, triangle-free noncollision, and the common-image cardinal lower bound. The path/cycle count and asymptotic analysis above are mathematical arguments, not assertions that those parts have been compiled. The separate exhaustive audit checks all greedy triples in labelled triangle-free graphs through six vertices using independent rank and matching algorithms. A pinned research-module compiler run is requested separately; this is not an OMA.solution and not an official root acceptance.
