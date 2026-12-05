# An acyclic square-free six-cube with 113 edges

There is a square-free subgraph of \(Q_6\) with 113 edges for which orienting retained edges from even to odd and missing edges from odd to even gives an acyclic orientation. Its six directional counts are \(20,17,19,17,22,18\). In the axis-major encoding of *acyclic_prefix_dp.md*, its mask is

    6b9e96699ca7d77f69b696695997a4fb69b69669dee96c9b

A topological order of the full orientation is

    0 16 20 4 5 21 17 1 9 13 33 49 48 53 52 3
    35 51 19 12 29 28 18 2 6 7 60 61 23 22 15 11
    43 41 45 37 36 32 34 39 38 57 25 27 59 31 24 56
    50 54 55 8 10 26 58 30 63 62 40 42 14 44 46 47

Reconstruct each retained edge by checking whether its even endpoint precedes its odd endpoint. The numbers of coordinate squares with zero through four retained edges are \(1,16,120,103,0\), respectively. The numbers of vertices of degrees zero through six are \(0,2,10,18,22,10,2\). In particular 34 vertices have degree at least four while 30 have degree at most three. The conjectured finite cap \((n+1)2^{n-2}\) and the all-vertex degree-tail inequalities both fail at dimension six. The exact six-dimensional maximum is not determined here.

## Exact insertion for a fixed odd order

Fix a permutation \(v_1,\ldots,v_{32}\) of the odd vertices. Once an even vertex has occurred it is called active, so each of its edges to a subsequent odd neighbor is retained. An even vertex can first be activated immediately before its first retained odd neighbor. Moving it forward to that point from any earlier position changes no retained edges. A vertex with no retained edges can be put last.

At \(v_t\) choose a subset of its even neighbors that contains all its already-active neighbors and make exactly the chosen ones active. For \(i,j\) in the chosen directions require \(v_t\oplus e_i\oplus e_j\) to occur earlier than \(v_t\). This condition holds because if both even vertices have appeared while both odd corners are still unprocessed, then all four edges of that square will be retained. Conversely a full square in the finished order would violate the condition at the earlier of its odd corners. Every square-free interleaving of the given odd order is therefore represented by the choices, and every sequence of allowed choices yields one.

Use the fixed order to list all legal neighbor subsets at each vertex. Write \(c_t\) for its largest legal size. The sum of \(c_t\) is an upper bound. An exact search allows successively larger total deficits from this sum. The state is the odd index, the active even vertices with any future odd neighbor, and remaining deficit. A failed state cannot succeed with less remaining deficit. Each later legal set must contain the future neighbors already forced there, so the minimum deficits under those individual constraints can be summed for pruning. This relaxation only removes branches that cannot meet the remaining budget.

## Search and replay

The first odd order with independent clique sum 113 that motivated this check has fixed-order maximum 111. A bounded adjacent-swap search subsequently produced two more distinct collections of pairwise distance-two comparisons at clique sum 113. Their fixed-order maxima were 111 and 113. Screening stopped at the first actual 113-edge witness. The receipt gives all three odd orders, complete interleavings, exact search traces and direct face checks. In the receipt, fixed odd labels are their low five bits, since parity determines the sixth bit. Search nodes count memoized recursion calls actually expanded, excluding terminal calls. These fixed-order upper bounds are determined by exhaustive integer search and do not require reproducing the search that selected the orders.

Run `node acyclic_q6_insertion.js` and compare stdout with *acyclic_q6_insertion.json*. The independent verifier uses only each returned full order and its edge sum, constructs the complete orientation, tests acyclicity by a topological sort, and examines every one of the 240 squares.

## Extension to every larger dimension

Given such a graph on \(Q_n\), use a copy of it in each layer of \(Q_{n+1}\). Retain the rung exactly when its endpoint at new bit zero has even parity. Every rung is then oriented from layer zero to layer one. The old orientations are the original and its reverse, so the full orientation is acyclic. Each mixed square has exactly one retained rung and hence cannot be empty or full. All other squares are copies of old squares.

For \(n\ge6\) this gives exactly \((n+1)2^{n-2}+2^{n-6}\) retained edges and \(2^{n-6}\) empty squares. Indeed the edge count obeys \(e_{n+1}=2e_n+2^{n-1}\), and the number of empty squares doubles. If \(p\) is retained edge density and \(v\) is empty-square density, then
\[
 p-\frac{n+1}{2n}=\frac1{32n},\qquad
 v=\frac1{16\binom n2},\qquad
 \frac{p-(n+1)/(2n)}{v}=\frac{n-1}{4}.
\]
Thus no fixed multiple of vacancy corrects this proposed finite bound in all dimensions. This construction has limiting edge density \(1/2\).
