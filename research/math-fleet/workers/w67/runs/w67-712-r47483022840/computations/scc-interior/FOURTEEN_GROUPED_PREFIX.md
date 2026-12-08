# Grouping the orthogonal residual excludes the last order-fourteen case

Consider a support-minimal stationary strict violation of the normalized coefficient-eight weighted bipartite square-cover inequality. ORTHOGONAL_PREFIX.md excludes three size patterns at order fourteen. For the remaining case let A be the larger side with eight vertices, B the other side with six vertices, and w the largest B weight. This note excludes that case, so any such violation has at least fifteen positive vertices.

## A second orthogonal variation

In the B prefix scalar retain the notation of ORTHOGONAL_PREFIX.md. First subtract the within-atom quadrature as there, leaving the residual evaluated at the average of f on each atom piece. For any collection S of whole vertices of total mass x within a part of mass A, let \(W=\int(r-f)=Z_A-1/(4j)\), \(W_S=\int_S(r-f)\), with j the price on that part. The integrals are unchanged when f is averaged on the pieces. For \(0<x<A\), Cauchy separately inside and outside S gives
\[
 \int(r-\bar f)^2 \ge \frac{W^2}{A}
     +\left(\frac1x+\frac1{A-x}\right)
        \left(W_S-\frac{x}{A}W\right)^2.                         \tag{1}
\]
This follows by expanding \(W_S^2/x+(W-W_S)^2/(A-x)\). Thus the second square is additional to the global moment and the within-atom quadrature already used. The general inequality applies to any weighted part and vertex subset. For the endpoint cases S empty or full the additional term vanishes.

Take S to be the A out-neighbours of w, with mass x, and \(d=(1-B+w)_+\). Since \(r_i\ge d\) for \(i\in S\) and the decreasing function f has maximum integral on a subset of length v equal to \(F_j(v)=[1-(1-v)_+^2]/(4j)\), we have \(W_S\ge xd-F_j(x)\). Also \(Z_A\le1/3\). In a cell with \(x\in[u,v]\), \(A\in[A_-,A_+]\), \(B\in[B_-,B_+]\), \(w\in[w_-,w_+]\), use
\[
 c_A=[u d_- - F_j(v) - (v/A_-)(1/3-1/(4j))_+]_+ .
\]
The extra contribution is at least \(b j(1/v+1/(A_+-u))c_A^2\). For the single vertex w on the B side one has \(r_w\ge(1-v)_+\), so with the same argument use
\[
 c_B=[w_-(1-v)_+ - F_h(w_+) - (w_+/B_-)(1/3-1/(4h))_+]_+ .
\]
Its extra contribution is at least \(a h(1/w_++1/(B_+-w_-))c_B^2\). A reciprocal with zero denominator in these conservative interval expressions is discarded. At an actual endpoint with no complement the corresponding c equals zero. The group refinements use only branches with positive lower w and strictly positive complement masses after the first-moment conditions anyway.

## Exact forest

The first stage uses the source-only orthogonal price of ORTHOGONAL_PREFIX.md on all 21 pairs of quartile counts. The four initial pairs whose whole cell is unresolved are subdivided by A and B masses in tenths. When needed the largest B weight is partitioned in twentieths. All remaining cases have counts (2,1) or (3,1). Let k be the large A count, T the sum of the remaining 8−k A atoms, and apply the mask, owner-square and split water-filling arguments from EIGHT_FIVE_FOREST.md. Propagate sorted lower bounds, using \(p_i\ge(A_- -T_+ -\sum_{j<i}h_j)/(k-i)\) for zero-based \(i<k\). All large A vertices joined to the first by edges with \(p_i p_0,wp_i,wp_0>1/4\) have identical membership in S. If this connected group has mass at least g and \(g d_->1/3\), they all point to w. Inside a pairwise compatible subgroup of h such vertices that contains two weights strictly above 1/2, at least one is geometrically marked. Its \(h-1\) distinct other owners have total weight at most \(1-w\). Thus the t-th smallest B atom is at most \((1-w)/(h-t)\), for \(1\le t<h\). Apply all these coordinate bounds simultaneously.

For each surviving mask, bound the mass x from \(xd\le1/3\), \(w(1-x)_+\le1/3\), and the totals of the eligible vertices, and subdivide at each multiple of 1/40. Apply (1) to both sides and add the corresponding extra scores before taking the minimum over all masks. The replay parses every branch, explicitly checks complete interval coverage and uses only exact rational arithmetic. It reports 620 empty leaves and 1,269 strict price leaves; 1,005 leaves invoke the refined group test. The smallest price score is 14590896768411479/14590360536192000.

Run node verify_fourteen_grouped_prefix.mjs with fourteen_grouped_forest.json in the same directory. These finite exclusions establish the fifteen-vertex floor for the real stationary reduction. The registered Erdos712 target and the unrestricted square-cover inequality remain open.
