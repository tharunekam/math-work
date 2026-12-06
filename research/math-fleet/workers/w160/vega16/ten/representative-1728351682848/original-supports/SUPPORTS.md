# Transfer to supports of the registered Vega graph

The 16-edge sparse-half result applies to every heavy weighting supported on any one of 148 explicit vertex sets of the original Vega graph. Those sets and their subsets comprise 63,329 of the 65,535 nonempty support masks. Of the 25,600 masks which pass the four mandatory support-positivity conditions in the registered upper-core branch, 23,438 are covered this way. These counts classify supports of one problem. Smaller supports can also fall under earlier results, and some masks cannot meet other hypotheses of the registered problem.

The largest recorded supports have fourteen vertices. One contains every vertex except core vertices 6 and 7. It remains applicable under all four registered support-positivity tests. The other two omit the endpoints of a pair required by one of those tests. Exactly 82 support masks have a twin quotient isomorphic to the full 16-edge representative, comprising 50 ten-vertex masks and 32 eleven-vertex masks. The remaining successful masks use more general graph homomorphisms.

## Lifting a half through a support homomorphism

Let $G$ be the original graph induced on the positive-weight support of $w$, and let $f:G\to H$ preserve edges. Set $W_j=\sum_{f(i)=j}w_i$. Preimages of independent sets of $H$ are independent in $G$, so $W$ satisfies the heavy independent-set inequalities. The 16-edge result supplies $0\leq t_j\leq W_j$ with total mass $1/2$ and ordered-edge cost at most $1/25$.

For $W_{f(i)}>0$ assign $s_i=w_i t_{f(i)}/W_{f(i)}$. Give zero mass to original vertices of zero weight. Each fiber has total $t_j$, so $s$ is a feasible half. Its cost is bounded by the sum over every ordered pair of fibers whose images are adjacent, because all products are nonnegative and the map preserves edges. That upper bound is exactly the ordered-edge cost of $t$. For the 82 exact twin quotients the fiber pairs are complete bipartite when adjacent and equality holds.

## The exact pivot requested by the registered branch

The fractional half can be converted into the required mask and single pivot. If two distinct coordinates lie strictly between zero and their respective weight bounds, shift mass from one to the other, preserving the sum. The feasible shifts form a closed interval containing zero in its interior. The quadratic edge cost as a function of the shift has second-order coefficient $-2$ on adjacent coordinates and zero on nonadjacent coordinates, since the graph is simple and the cost counts ordered edges. Concavity gives an endpoint of cost at most the starting cost. At least one more coordinate reaches a bound at that endpoint. After finitely many moves, at most one coordinate is strictly between its bounds.

Let $I$ be the coordinates saturated at positive weight. The remaining positive coordinate, when present, supplies the pivot $j$. Its mass is $1/2-\sum_{i\in I}w_i$ and lies between zero and $w_j$. If no coordinate is fractional, the saturated weights total exactly $1/2$. Some positive-weight coordinate lies outside $I$ because the total original weight is one, so it can be chosen as a pivot of mass zero. This yields the exact existential conclusion used in the canonical definition of H2 for every covered support, subject to its hypotheses.

## Finite verification

The source labeling is bound to the original Lean declaration by its Git object and content digest. The verifier checks all 41 original edges directly against the original rule for the core, the six-cycle, and the two additional vertices. Each of the 148 explicit maps is edge-preserving. Subsets of those domains are then marked. A separate exhaustive procedure proves that the 2,206 unmarked masks admit no map to this specific representative: it propagates allowed target vertices across edges, branches on a smallest remaining domain, and examines every value before rejecting. This establishes exactness of the homomorphism count. The independent checker also verifies every cell of each of the 82 explicit twin quotients.

Run `node verify.mjs` in this directory. The computation is independent of the proof of the 16-edge graph, which is recorded at 2931287d1b40bb2c1dfaebd9cf0380d665f5d2e5. The present result is a support restriction of the registered claim; weights positive on all sixteen vertices remain outside this transfer.
