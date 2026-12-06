# Three positive values on every remaining order-nine support

Every strictly positive weighting with at most three distinct vertex capacities on any of the nineteen nine-vertex Andrásfai obstructions has a sparse half of unordered energy strictly below \(1/50\). The same holds on any of the 51 supports assigned to template 2037 whenever its nine target class masses have at most three distinct values. The within-class weights are unrestricted.

For a partition into three nonempty capacity groups, order them from largest to smallest. Write \(A\) for the first group, \(B\) for the union of the first two, and \(M\) for the full support. With \(u_C\) denoting uniform mass on \(C\), write the per-vertex capacities as \(h\ge j\ge k>0\). The weighting is the convex combination
\[
 |A|(h-j)\,u_A+|B|(j-k)\,u_B+|M|k\,u_M .
\]
Thus it suffices to cover every triangle for a proper chain \(A\subset B\subset M\), allowing equality among the levels. A positive weighting uses a positive coefficient at \(u_M\).

The nineteen original supports have 57,475 unordered three-block partitions and 344,850 ordered cones. Exact induced graph isomorphisms reduce these to 7,404 order cones across two original templates, masks 2037 and 2041. On 7,222 of the cones, a single triple of physical endpoint half selectors works on the whole initial triangle. Elsewhere, the exact certificate uses edge subdivisions. In four cases the split inserts the non-dyadic balanced weight with capacities proportional to two on \(A\) and one on \(B\setminus A\). Those points occur on a proper five-cycle blow-up face. The largest subdivision depth is seven.

On each final triangle, affinely interpolate three listed box halves. Each is specified by its full set and optional pivot in the original graph. Their three diagonal energies and three symmetric mixed energies are at most \(1/50\). Every full-support vertex has a strictly better diagonal. A vertex without full support is supported inside the original proper set \(B\). Consequently, every positive weighting on \(M\) has a positive barycentric coefficient at a strict diagonal. Its interpolated original half has cost strictly below \(1/50\).

The independent BigInt checker rebuilds all 8,011 triangular leaves, 24,033 original half vectors, 24,033 mixed controls, and 8,656 strict full-support diagonal occurrences. It checks all 344,850 original order cones. It requires no optimizer or floating-point arithmetic. The numerical target here is the original nine-vertex induced graph, with all nine weights allowed to vary under the stated number-of-values condition. The two-value result on all 120 remaining supports is in `Two-positive-values.md`.
