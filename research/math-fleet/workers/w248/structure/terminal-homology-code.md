# Two independent surviving cycles force a larger connected distance tail

Let σ_n be the shortest word length of a nonidentity element of PSL₂(ℤ) that dies in Q_n=SL₂(ℤ/n)/{±I}. Let C be a connected component of an induced distance tail U_d=⋃_(j≥d)L_j, and attach its complete native hexagons as in the W03 terminal criterion. Write τ for the first mod-two homology rank after attaching them. If τ≥2, then

    |V(C)| ≥ ⌈3σ_n/2⌉−1.

More generally, whenever 1≤k≤τ,

    |V(C)|+k−1 ≥ Σ_(i=0)^(k−1) ⌈σ_n/2^i⌉.

This uses the length of nontrivial congruence relations, not the ordinary girth six of the unfilled graph.

## Proof of the distance bound for surviving cycles

Every mod-two 1-cycle in the induced graph is a sum of edge-disjoint simple cycles. If its homology after attaching complete native disks is nonzero, some one of those simple cycles survives. A surviving simple cycle has at least σ_n edges. In fact a cycle of length <σ_n lifts to a closed simple cycle in the integral tree of hexagons. Its edge set modulo two bounds disks whose vertices lie among vertices of that cycle: split on a shared separating rotation edge whenever the cycle crosses between both sides of it. The endpoints of that chord belong to the original cycle, so each split uses only existing vertices. Induction ends at single native hexagons. Project these disks back to C. Each projected hexagon is complete in C, since all its vertices belong to C and C is induced. Thus the original short cycle bounds in the filled complex. This argument works for each individual cycle, even if other, longer loops in C do not lift closed.

Fix a spanning tree of C. The fundamental cycles of its non-tree edges generate its graph cycle space, so choose k chords whose cycles are linearly independent in the filled homology. Their mod-two linear combinations give a k-dimensional binary linear code on at most |V(C)|−1+k edges: only the spanning tree and these k chords are needed. Every nonzero word has weight ≥σ_n by the preceding argument. For k=2 the three nonzero codewords together cover each used edge exactly twice. Hence 3σ_n≤2(|V(C)|+1).

For general k the binary code bound has a short proof. Choose a least-weight nonzero word w, of weight δ≥σ_n, and delete its support from every word. The resulting kernel is exactly {0,w}: any other nonzero word supported there has weight at least δ, and equality on a support of size δ forces it to equal w. In the image, any nonzero word coming from v has weight at least ⌈δ/2⌉ after deletion, because |v|+|v+w|=δ+2|v outside supp w| and both terms on the left are ≥δ. Induct on the dimension and use the monotonicity of the ceiling terms. This yields the stated bound, including integer rounding.

## Consequence for the original tail comparisons

At even n>2 a strict projective increase requires τ≥2 in at least one component by the W03 Euler characteristic criterion. Therefore if every component of U_d has fewer than ⌈3σ_n/2⌉−1 vertices, all subsequent projective comparisons are weakly decreasing. Previously the sufficient component-size threshold derived from lifting the whole component was σ_n, and that stronger local hypothesis guaranteed strict projective descent. Here the larger size threshold allows rank one and guarantees weak descent.

For the original signed sequence at even n, the same conclusion holds from j≥max(d,3,B+1), where B is the last positive translation-delay index. In the ordinary even cutoff polynomial the correction has no positive increment there; in the delayed-antipode case its only two possibly positive increments occur at B−1 and B. Hence these signed comparisons inherit projective weak descent. Equivalently a late signed rebound after the cutoff requires a single projective tail component of size at least ⌈3σ_n/2⌉−1. The sharp integral trace bound gives σ_n≥(2/log α)log n−O(1), so the new necessary component size is at least (3/log α)log n−O(1) uniformly. The comparison at earlier radii and the odd-level horizontal term remain open.
