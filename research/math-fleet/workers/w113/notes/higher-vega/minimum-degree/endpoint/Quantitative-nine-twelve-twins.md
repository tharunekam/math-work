# Finite twin quotients for failed nine- and twelve-position properties

Let \(m=3\) or \(4\). A finite maximal triangle-free graph \(G\) with positive capacities has a marked sequence of \(3m\) vertices in which every vertex sees at most \(m\) positions (with repetitions counted). Define
\[
 c=10^{-1103},\quad R=\binom{2m}{m},\quad Q=\binom{3m}{m},\quad
 \eta=\frac{c}{100R},\quad K=(2+\lceil1/\eta\rceil)(2+\lceil2/c\rceil),
 \quad N=QK^R.
\]
For integers \(s\ge1\) let \(D_s=\lceil(s+1)^{(s+1)/2}\rceil\), and put
\[
 \gamma_m=\min\left\{10^{-1120},\,\frac{1}{12{,}000{,}000(3m+1)D_N}\right\}.
\]
If the weighted minimum degree of \(G\) is at least \(1/3-\gamma_m\), the physical sparse-half minimum is at most \(1/50\). Neither regularity nor distinctness of the marked vertices, nor an initial lower bound on nonedge codegrees, is assumed. The \(D_3\)-failure statement holds without imposing \(D_2\). The \(D_4\)-failure statement holds even if an earlier property fails. With uniform capacities, rounding gives the ordinary floor half.

We establish an independent structural statement. Suppose instead the pointwise shortfall is \(a\le10^{-1120}\) and every nonedge of distinct vertices has codegree greater than \(c\). Then all vertices seeing exactly \(m\) positions belong to at most \(N\) exact twin classes. The entire graph has at most \(N+2^N\) exact twin classes. Here twins have identical original open neighborhoods on *all* physical vertices.

### Normal types and local degree floors

The sum of the \(3m\) marked degrees is at least \(m-3ma\). Since no vertex sees more than \(m\) positions, weight \(\tau\) of all vertices seeing fewer than \(m\) positions is at most \(3ma\). The other vertices have at most \(Q\) types, indexed by their \(m\)-subsets of the positions. Call them normal. Two overlapping types cannot be adjacent. Two disjoint types \(A,B\) can have a common normal neighbor only in the unique complementary \(m\)-type \(C=[3m]\setminus(A\cup B)\). If \(C\) is unoccupied, every \(A,B\) pair is an edge, since all exceptional vertices together weigh \(\tau<c\).

If \(A,B,C\) are all occupied, consider these three physical classes in cyclic order \(A\longrightarrow B\longrightarrow C\longrightarrow A\). An outside normal type can be disjoint from *at most one* of the three: if disjoint from two, its \(m\) labels would be precisely the third. For class \(i\), write \(o_i\) for the mass of outside normal types disjoint from it and \(w_i\) for its own mass. Then \(\sum o_i\le1-\tau-\sum w_i\). Every vertex in \(i\) has local degree at least \(1/3-o_i-a-\tau\). Hence there are numbers \(L_i\le1/3-o_i\) with \(\sum L_i=\sum w_i\). For example subtract \((1-\sum o_i-\sum w_i)/3\) from each \(1/3-o_i\). All local degree lower bounds \(L_i-b\) hold for \(b=a+\tau\), with \(b\le\eta\) and \(\tau<c/4\).

Choose consistent offsets \(d_{i+1}-d_i=L_i-w_{i+2}\), and set \(P_i(x)=d_i+\deg_{i+1}(x)\). For an actual forward edge \(x\in i,y\in i+1\), the uncovered mass of the third class equals
\[
 w_{i+2}-\deg_{i+2}(x)-\deg_{i+2}(y)
             =P_i(x)-P_{i+1}(y)+L_i-\deg_{\rm local}(x).
\]
The neighborhoods are disjoint by triangle-freeness. Thus its uncovered mass is at most \(P_i(x)-P_{i+1}(y)+b\), and each actual forward edge satisfies \(P_{i+1}(y)\le P_i(x)+b\). Conversely, for a nonedge \(x\in A,y\in B\), there are more than \(c-\tau\) common neighbors \(z\in C\). Along \(y\longrightarrow z\longrightarrow x\) every such \(z\) satisfies
\[
                 P_A(x)-b\le P_C(z)\le P_B(y)+b .
\]
In particular \(P_B(y)\ge P_A(x)-2b\) on every nonedge.

### Packing the possible neighborhoods of a single local type

For one \(A\)-to-\(B\) coordinate, bin \(P_A(x)\) into intervals \([t,t+\eta)\). At most \(2+\lceil1/\eta\rceil\) bins are used because the range in a single phase has length at most one. For every \(x\) in this bin all \(B\)-vertices with \(P_B<t-2b\) are neighbors, and all with \(P_B>t+\eta+b\) are nonneighbors. Consider the intervening \(B\) band and the fixed \(C\) band
\[
                          J=[t-b,t+\eta+2b].
\]
If \(x\) misses even one \(B\)-vertex in the intervening band, its \(C\)-neighbors with potentials in \(J\) have mass bigger than \(c-\tau\), by the common-neighbor bounds just proved. All \(x\) missing none have the same entire \(B\)-neighborhood.

If two vertices \(x,x'\) in the \(A\) bin have a common \(C\)-neighbor \(z\) in \(J\), each actual edge \(z\longrightarrow x\) or \(z\longrightarrow x'\) leaves uncovered at most \(\eta+3b\) of \(B\). Their \(B\)-neighborhoods are both disjoint from \(N_B(z)\), and each misses at most \(\eta+3b\) of its complement. Hence their symmetric-difference distance in \(B\) is at most \(q=2\eta+6b\).

In a set of vertices of the bin whose \(B\)-rows are pairwise at distance bigger than \(q\), at most one has no missing ambiguous \(B\) edge. The other vertices have pairwise disjoint \(J\)-neighbor sets each weighing more than \(c-\tau\), so their number is at most \(1/(c-\tau)\). Choose a maximal such separated set; every \(B\)-row is within \(q\) of a representative. The pair consisting of the bin and representative labels has at most \(K\) possibilities. Two vertices with the same code have \(B\)-row distance at most \(2q\le16\eta\). This estimates each *individual* physical row; there is no small set of unclassified normal vertices.

A fixed normal type \(A\) has at most \(R\) disjoint normal types \(B\). Constant full joins and nonedges require no code. For every other coordinate use the above local triangle with the orientation \(A\longrightarrow B\); these choices can be made separately. Two normal vertices of the same type sharing every code have original full-neighborhood distance at most
\[
                 16R\eta+\tau<c .
\]
Distinct neighborhoods in a triangle-free graph with the given codegree condition have distance at least \(c\). Indeed if \(v\) sees \(x\) but misses \(y\), the common neighbors of \(v,y\) belong to \(N(y)\setminus N(x)\). If \(v=y\), the adjacent \(x,y\) have disjoint neighborhoods each of degree at least \(1/3-a\). Consequently the code recovers genuine twins. This gives \(QK^R=N\) normal classes. An exceptional vertex is either complete or anticomplete to each of these actual twin classes. Two exceptional vertices with the same incidence word on them have full-row distance at most \(\tau<c\); they too are twins. This proves the asserted whole-host bound.

### Applying the finite-host inverse without paying for exceptional incidence words

Suppose \(\beta(G)>1/50\) and \(a\le\gamma_m\). By [uniform six-position coverage](Quantitative-six-mark-coverage.md), every original nonedge has codegree greater than \(c\): for nonadjacent \(u,v\) repeat \(u,v\) and one common neighbor twice each. Thus the preceding packing applies. Delete the exceptional vertices and normalize the remaining weights. The total variation from the original distribution is \(\tau\); its sparse-half minimum is at least \(1/50-\tau\), by clipping and replenishing physical halves. Its minimum degree is at least \(1/3-a-\tau\), since deletion costs at most \(\tau\) at any row and normalization raises the remaining degrees. It maps into its actual triangle-free quotient on at most \(N\) twin classes. The choice of \(\gamma_m\) ensures \(a+\tau\le1/(12{,}000{,}000D_N)\) and \(\tau<10^{-6}\).

The [bounded-host inverse](../Below-one-third-bounded-hosts.md) gives a five-cycle map on the entire surviving graph. Delete the original edges incident to the exceptional vertices, of unordered mass at most \(\tau\), and assign each isolated vertex any of the five labels. The [one-sided restoration theorem](../One-sided-edit-neighbourhood.md) now implies a sparse half on the original graph, contradicting \(\beta(G)>1/50\). Only the determinant for the \(N\) normal classes was required.

An inverse conclusion also follows under the explicit codegree hypothesis, independently of the strict-counterexample assumption. If all distinct nonedges have codegree greater than \(c\), the degree shortfall is at most \(\gamma_m\), and \(\beta(G)\ge 1/50-5\cdot10^{-7}\), then after deleting vertices of weight at most \(3m\gamma_m\) the **whole remaining graph** admits a five-cycle homomorphism. Indeed the same exact normal quotient applies, and the normalized surviving minimum remains above the finite-host inverse threshold \(1/50-10^{-6}\).

[Exact local-identity and packing checks](verify_marked_twin_packing.mjs) · [Replay](marked-twin-packing-replay.json).
