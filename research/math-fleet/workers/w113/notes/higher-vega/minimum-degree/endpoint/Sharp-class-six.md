# The sharp sparse-half constant for the sixth twelve-slot class

For the 23 weighted type polytopes of the sixth twelve-slot class, the greatest possible minimum unordered half-edge cost is exactly **\(1/54\)**. In the corresponding finite maximal triangle-free graphs of minimum degree at least \(n/3\), some \(\lfloor n/2\rfloor\)-set induces at most \(n^2/54\) edges. A six-regular maximal triangle-free four-chromatic graph on 18 vertices attains equality, with six edges in its sparsest nine-set. Each uniform blow-up of that graph also attains the normalized bound. The improvement over \(745/39744\) is exactly \(1/4416\).

The underlying reduction, original adjacency and exact polytope census are in **Twelve-slot-class-six.md**, at commit **fabfb55440c4f1adf3c26764ff403207f935221f**. The original polytope file has Git blob **7910f70ef2e6629c0f4f01ba8d0c0d5281e79c01** and SHA256 **049b67d8796924aeb3dfa8fea5ba750db53d2fe12172da163c0f3ac39d790208**.

## A common upper bound

Write a weighting in a cell as \(w=\sum_{j=1}^m\lambda_jv_j\), where \(m\in\{2,3,4\}\) and the coefficients are nonnegative with sum one. For a permutation \(\pi\) sorting those coefficients in decreasing order, use the generators
\[
 u_r=\frac1r\sum_{j=1}^r v_{\pi(j)},\qquad 1\le r\le m .
\]
Then \(w=\sum_r r(\lambda_{\pi(r)}-\lambda_{\pi(r+1)})u_r\), with \(\lambda_{\pi(m+1)}=0\). Every point therefore belongs to a permutation chamber, including ties.

Some chambers split an edge \(u_i,u_j\) at \(z=(1-t)u_i+t u_j\), with \(t=1/2\) or \(t=2/3\). The two children replace either \(u_i\) or \(u_j\) by \(z\). For coefficients \(a,b\) at the two respective endpoints, compare \(a/(1-t)\) and \(b/t\). Their minimum is a feasible coefficient of \(z\), leaving at least one old coefficient zero. This covers the original convex hull exactly. In cells 108 and 147 a split two-thirds of the way from the second prefix-average to the fourth locates \((1/3,1/3,1/6,1/6)\) in the affected permuted coordinates.

On a leaf with generators \(u_1,\ldots,u_m\), an order \(o\) of the types defines a feasible half \(x_{oi}\) of each \(u_i\) by greedy filling. If \(w=\sum a_i u_i\), then \(\sum a_ix_{oi}\) is a true half of \(w\). For the original disjointness adjacency \(A\), the certificate supplies a probability distribution on orders such that
\[
  \frac12\sum_o p_o x_{oi}^{\mathsf T} A x_{oj}\ \le\ \frac1{54}
  \quad(1\le j\le i\le m).
\]
Multiplying by \(a_i a_j\) and summing over ordered pairs bounds the expected unordered edge cost by \(1/54\). At least one order attains this upper bound or improves it.

The independent rational replayer checks all **392** permutation chambers, **424** leaves and **4,088** distinct generator-pair inequalities counted leaf by leaf. There are 16 midpoint splits and 16 two-thirds splits. The packet uses 149 distinct order indices summed over the cells and 661 positive mixture terms counted across leaves. The check includes every permutation, every integer probability weight, the complete disjointness adjacency, the individual half capacities, and every cross coefficient.

For a finite blow-up, a true half subweight lifts by distributing its selected mass among the vertices of each type. While two physical vertex occupancies are fractional, preserve their sum and move to a cheaper endpoint. The quadratic coefficient under such a transfer is \(-1\) for adjacent vertices and zero otherwise, so at least one endpoint has no larger edge cost. Iteration leaves at most one fractional vertex. Dropping it if necessary gives a \(\lfloor n/2\rfloor\)-set of no greater cost. The same subset works in any spanning subgraph.

## An extremizer on 18 vertices

For support mask 3, use the following types in increasing order and their indicated fiber sizes.

| Type | 30 | 156 | 180 | 204 | 225 | 228 | 1224 | 1546 | 1601 | 1793 | 2100 | 2322 | 2337 | 2818 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Size | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 2 | 1 | 1 | 2 | 2 | 1 |

Join two fibers completely when their type masks are disjoint. The sizes above come from the centroid of the three registered corners. All 18 vertices have degree six. The replayer checks triangle-freeness, the common neighbor of each nonedge, the twelve occupied landmark rows and their four incidences per vertex, and proper colorability with four colors. Exhaustive three-coloring fails. Consequently this is a genuine member of the original maximal triangle-free class. It fails the additional \(\mathcal D_3\) condition, with an explicit six-slot witness in the receipt.

For the lower bound on all real half selectors, the same two-coordinate transfer within the fiber-occupancy box makes all but at most one fiber occupancy an endpoint. Capacities are integral and total occupancy is nine, so a partial occupancy at such an endpoint is integral as well. Enumerating all full-fiber subsets and all possible strictly partial pivots gives **7,892** distinct endpoints. Their least cost is six. Hence the normalized real minimum is \(6/18^2=1/54\). The receipt includes a minimizing occupancy and the complete size and graph checks. Scaling both capacities and half occupancies by a common positive integer proves the same normalized minimum for every uniform blow-up.

The positive centroids in masks 12, 96 and 144 give the same extremizer up to a fiber-size-preserving graph isomorphism. The verifier checks all entries of three explicit bijections, and separately replays the 7,892 endpoints for each labeled occurrence.

## Reproduction

From this directory run **python3 -S verify_class_six_sharp.py** on the registered **landmark-six-clipped.json** and **class-six-sharp.json**. Optional command arguments specify those two paths in order. The script uses the Python standard library and exact rational arithmetic. **class-six-sharp-replay.json** contains the source digests, all cellwise counts and bounds, and all four labeled extremal witnesses.
