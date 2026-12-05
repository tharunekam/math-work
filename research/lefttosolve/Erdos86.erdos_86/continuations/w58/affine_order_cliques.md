# A sharp bound for orders built by recursive affine cuts

For \(n\ge1\), let \(V\) be one parity class in the binary \(n\)-cube, an affine space over the even vectors. Give \(V\) a total order. For \(v\in V\) define \(J_v\) on the coordinate labels by putting \(ij\) in \(J_v\) when \(v+e_i+e_j\) is earlier than \(v\). Throughout, the clique number of a graph on one label is one.

An order on a finite binary affine space is *recursively split by affine hyperplanes* if the singleton order is allowed and otherwise a nonconstant affine functional separates its first half from its second half, with each restricted order recursively split. The functional and the subsequent choices may depend on the full sequence of previous decisions. Any affine slice of such an order is again recursively split: at each decision, discard a constant test or restrict the two halves along the nonconstant test.

**Theorem.** For every recursively split order on \(V\),
\[
 \sum_{v\in V}\omega(J_v)\ \le\ 2^{n-1}(n+1)/2 .
\]
In particular, this bounds the edge count of every square-free cube graph for which the order on odd vertices is recursively split and every pair of retained directions at an odd vertex \(v\) has earlier opposite odd corner. A topological order of the canonical parity orientation has this latter pair property, since the missing side of the pair's square provides a directed two-step path from the opposite corner to \(v\). Only the indicated shore is used.

**Proof.** More generally take an affinely independent nonempty set \(S\) in a binary affine space, and a coset \(V\) of the vector space spanned by the differences \(s+t\) for \(s,t\in S\). At \(v\in V\) join \(s,t\in S\) if \(v+s+t\) is earlier than \(v\); the sum \(s+t\) denotes their translation vector. We bound the average clique number by \((|S|+1)/2\). For \(|S|=1\) equality holds. At the first cut the linear part \(\ell\) is nonzero on the span of the differences of \(S\). The labels split into nonempty \(A,B\) according to their functional values (extend the labeling affinely from one chosen origin of \(S\)). The difference has \(\ell(s+t)=1\) exactly for labels in different parts.

Let \(a_v,b_v\) be the clique numbers using just the corresponding labels. In the earlier half no cross-part edge is possible, so \(\omega(J_v)=\max(a_v,b_v)\le a_v+b_v-1\). In the later half all cross-part edges are present and \(\omega(J_v)=a_v+b_v\). For the \(A\)-labels, partition each half into cosets of the span of differences of \(A\). The coset-restricted order has the same internal tests and is recursively split, so induction bounds the mean \(a_v\) in either half by \((|A|+1)/2\). The same holds for \(B\). The halves have equal cardinality, giving
\[
 \mathbb E\omega(J_v)\le (|A|+1)/2+(|B|+1)/2-1/2=(|S|+1)/2.
\]
The cube case takes \(S=\{e_1,\ldots,e_n\}\). The terminal recursion may also use arbitrary orders on affine spaces of dimension at most four, since the independent one-shore enumeration through five labels gives the same sharp bound there, and arbitrary orders on smaller slices are included.

**Sharpness on actual edge sets.** Order the pairs of cube vertices differing in coordinate zero by descending numerical value of the other \(n-1\) bits, placing the even vertex first in each pair. The induced odd order successively cuts by individual bits. All edges in direction zero are retained and exactly half in every positive direction. In a square involving a positive direction, its two parallel edges in that direction cannot both be retained, since toggling the other coordinate reverses the parity of their respective endpoints with the positive-direction bit equal to one. The parity orientation follows the displayed total order. This gives exactly \(2^{n-1}(n+1)/2\) edges, including the case \(n=1\).

**Stability under order changes.** For any reference order \(\prec_0\) as in the theorem, count \(I_2\) unordered pairs at Hamming distance two with different relative order in a given order \(\prec\). Then \(\sum_v\omega(J_v^\prec)\le 2^{n-1}(n+1)/2+I_2\). Sort one order into the other by adjacent interchanges of inversions, each inverted pair interchanged once. At distance two exactly one of the two affected local graphs gains the coordinate-pair edge while the other loses it, so the sum increases by at most one. At other distances no local graph changes.

This supplies an exact finite result for a class of orders in the acyclic square-free cube problem and a separate order-only inequality. The unqualified bound for arbitrary orders holds through five coordinate labels. A six-cube order and actual acyclic square-free graph with 113 edges violate its unqualified six-dimensional prediction of 112. See the accompanying acyclic_q6_insertion.md certificate.

## Exact nonnegative directional support

Let \(w_i\ge0\) and write \(p_i\) for the fraction of direction-\(i\) edges retained. The same recursively split class satisfies the sharp inequality
\[
 \sum_i w_i(2p_i-1)\le \max_i w_i .
\]
Replace every clique number in the induction by its maximum weight. The two internal clique weights are at least the largest single label weights \(M_A,M_B\) in their respective parts. The earlier-half comparison saves at least \(\min(M_A,M_B)\). Each child contributes at most half its total weight plus half its largest label weight; averaging the saving gives the desired half of total weight plus half of \(\max(M_A,M_B)\) for the combined clique weight. Averaging on the odd shore gives the inequality. Taking the maximizing axis as the full direction in the explicit construction attains the bound for every nonnegative weight vector. In particular \(\sum_i(2p_i-1)_+\le1\) by choosing indicators of the positively biased directions.

## Compatible orders on both shores

There is a second sufficient assumption allowing arbitrary orders within each individual shore. Suppose the parity orientation of the square-free graph admits a topological order and there is an odd translation \(t\) for which the order of odd pairs at distance two agrees with the order of their translates on the even shore. At odd \(v\) put \(S\) equal to its retained directions and \(T\) equal to those at the even \(v+t\). A pair \(i,j\in S\) forces \(v+e_i+e_j\) earlier than \(v\), while a pair \(i,j\in T\) forces \(v+t+e_i+e_j\) later than \(v+t\). Therefore \(S\cap T\) has at most one label. The two weighted degrees sum to at most \(\sum_i w_i+\max_i w_i\). Averaging gives the same directional bound for any nonnegative \(w\). Arbitrary odd translations may be used, including translations in a single coordinate.

More generally let \(I_t\) count the unordered odd pairs at distance two which disagree after translation. Each pair of labels in \(S\cap T\) forces a distinct disagreement, and the common pair cannot be counted at the other endpoint, where the odd comparison is reversed. Hence
\[
 \sum_{v\text{ odd}}\binom{\max(0,D(v)+D(v+t)-n)}{2}\ \le I_t .
\]
The piecewise linear interpolation of \(k\mapsto\binom{k}{2}\) on \(k=0,1,\ldots\), extended by zero to negative arguments, is convex and nondecreasing. Thus \(I_t/2^{n-1}\) is at least its value at \(n(2p-1)\). A sequence of acyclic counterexamples of density bounded above one half would require a positive proportion of reversed distance-two comparisons between its shores for every odd translation. This is a necessary condition and does not assert the existence of a compatible shift in general.
