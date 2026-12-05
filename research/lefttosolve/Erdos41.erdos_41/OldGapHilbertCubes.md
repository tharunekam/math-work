# Recurring cubes with directions from disjoint old pairs

Suppose an infinite integer B₃ set \(A\subseteq\mathbb N\) has positive upper cubic density. There are three disjoint subsets of \(A\), a positive-upper-cubic-density anchor set \(E\), an infinite set of old endpoints \(D\), and a reservoir \(C\) containing the new three-colored shells. There are positive superincreasing gaps \(d_n=b_n'-b_n\), where all endpoints \(b_n,b_n'\in D\) are distinct, and one sequence of disjoint critical shells in \(C\) with this property.

For every fixed nonempty finite \(F\subset E\) there is \(k_F\) such that **for every finite** \(J\subset\{k_F,k_F+1,\ldots\}\), the exact integer pattern
\[
    P(F,J)=F+\left\{\sum_{i\in I}d_i:I\subseteq J\right\}
\]
has at least \(\beta_{F,J}N_j\) translated copies in the three-colored triple sumset of every sufficiently late retained shell of upper height \(N_j\). Here \(\beta_{F,J}>0\) can depend on both parameters. The same gaps and shells work for every fixed finite pattern and every fixed finite set of tail directions. All \(|F|2^{|J|}\) entries of a pattern are distinct. For a fixed pattern a positive multiple (dependent on that pattern) of \(N_j^{1/3}\) of its translated copies may be chosen vertex-disjoint *between* copies. A single copy has the internal intersection bounds below.

If \(A\) has positive lower cubic density, there is simultaneously the logarithmic-scale conclusion of *ThreeSumPatternCopies.md*: a common base \(b>1\) and arbitrarily long disjoint intervals of consecutive shell indices such that each fixed \(P(F,J)\) has positive-density translations in at least one shell of every \(K_{F,J}\) consecutive indices inside every sufficiently late such interval. The gaps and the anchor set are fixed across those intervals. The positive proportions, onset and recurrence length can vary with the finite pattern.

## Translation limits

Partition the increasing enumeration of \(A\) cyclically into five classes. Use class zero for the ambient anchor set \(B\), class one for old endpoints, and classes two through four for the colored triple sums. Each class has the same order of growth in the critical shells and at the selected prefix heights as in the four-class proof. Pick an increasing subsequence \(c_i\) of the endpoint class with \(c_{i+1}-c_i\to\infty\); its range may serve as \(D\).

Replace the earlier space \(\{0,1\}^B\) by the full binary shift \(X=\{0,1\}^{\mathbb Z}\). For a shell with colored triple sumset \(S_j\), take the law \(\nu_j\) on \(X\) of \(x(t)=\mathbf1_{S_j}(z+t)\), where \(z\) is uniform on \(Z_j=[0,3N_j]\). Write \((T^a x)(t)=x(t+a)\). Every subsequential weak limit of these laws as \(j\to\infty\) is shift invariant: shifting the sampled interval by one changes any event probability by at most \(2/|Z_j|\). Each fixed integer coordinate is hit with probability at least a common \(\delta_0>0\) in the limit. For the upper-density result use a convergent subsequence with limit \(\nu\). For the lower-density result use the zeroth measure \(\nu=\lambda_0\) in a point of the minimal shell-shift system of the preceding note; every measure coordinate here is still invariant in the *integer* shift coordinate by the same boundary estimate.

## Old-gap recurrence

For \(\nu\)-almost every \(x\), every neighborhood \(U\) of \(x\), and every tail index \(L\), there are \(j>i\ge L\) with \(T^{c_j-c_i}x\in U\). To see this first fix a basic cylinder \(U\) and \(L\). Put
\[
 H=\{x\in U:T^{c_j-c_i}x\notin U\text{ for all }j>i\ge L\}.
\]
The sets \(T^{c_i}H\), \(i\ge L\), are pairwise disjoint. Indeed, from \(T^{c_i}x=T^{c_j}y\) for \(x,y\in H\), one gets \(x=T^{c_j-c_i}y\in U\), contrary to \(y\in H\). Invariance and finiteness of \(\nu\) imply \(\nu(H)=0\). Intersect the resulting full-measure sets over the countable cylinder basis and all \(L\).

As before, reverse Fatou in the anchor prefixes \(B\cap[0,N_j]\) gives positive probability that \(E=\{p\in B:x(p)=1\}\) has positive upper cubic density. Choose such an \(x\) from the support of \(\nu\) at which the old-gap recurrence holds. Write \(U_k\) for the cylinder agreeing with \(x\) on \([-k,k]\). Inductively choose endpoints in successively disjoint tails and gaps \(d_n\) so that
\[
 T^{\sum_{i\in I}d_i}x\in U_k
 \qquad(1\le k\le n,\ I\subseteq\{k,\ldots,n\}).
\]
At stage \(n+1\), intersect \(U_{n+1}\) with all \(T^{-\sum_{i\in I}d_i}U_k\) occurring in the already established finite list. This is an open neighborhood of \(x\). The old-gap recurrence in a sufficiently late tail gives the next \(d_{n+1}\) with \(T^{d_{n+1}}x\) in that neighborhood. As the consecutive gaps of \((c_i)\) tend to infinity, choose that tail to ensure \(d_{n+1}>2\sum_{i\le n}d_i+n+1\) and that its endpoints have not been used before. This proves the induction, including the empty sum.

For any fixed \(F\subset E\) choose \(k_F\) sufficiently large that \(F\subset[-k_F,k_F]\) and the separation of distinct finite sums of gaps from that tail exceeds \(\max F-\min F\). The gap growth guarantees the latter by taking the largest index in a symmetric difference. Induction shows \(x(t)=1\) for every \(t\in P(F,J)\). Since \(x\) lies in the support, the cylinder requiring these finitely many hits has positive \(\nu\)-measure. Weak convergence gives the first conclusion, with a positive fraction of translations for each fixed finite cylinder. In the lower-density version the bounded-return and diagonal-transfer proof for the minimal shell-shift system applies to the countable family of these cylinders. Finally, a pattern of size \(h\) uses at most \(3h\) vertices and a vertex occurs in at most \(h m^2\) candidate copies, so greedily selecting translates gives the claimed disjointness between copies.

## Local intersection bound

Fix a translated cube and two of its entries indexed by \((f,I)\) and \((f',I')\). Their difference is an integer linear relation with \(r=\mathbf1_{f\ne f'}+|I\mathbin\triangle I'|\) old terms on each side, one difference per flipped direction and the anchor difference when present. On its two sides all old terms are distinct, since the endpoints are pairwise disjoint and the anchors are disjoint from them. If the two representing triples share \(s\) coordinates, cancellation yields equal sums with \(r+3-s\) terms on each side. For \(1\le r\le3\), equality with \(s\ge r\) would contradict B₃: pad to three terms if needed, then every old term would have to appear on both sides, whereas the old and colored reservoirs are disjoint. Thus the triples share at most \(r-1\) vertices. In particular every edge uses two vertex-disjoint triples, whether that edge changes one cube direction or changes only the anchor. Two-coordinate diagonals share at most one vertex.

Finite feasibility persists. In the free-coordinate construction of *ThreeSumPatternCopies.md*, the integer labels of the columns can be **any prescribed finite set of distinct integers**: the full-cell comparison uses only that different columns have different labels. Keeping the original prefix fixed, encode its vertices and these labels faithfully on the unscaled integer coordinate by taking the base larger than six times their largest absolute value plus six. Consequently any one finite pattern \(P(F,J)\) may be planted using completely disjoint new triples arbitrarily far beyond an old B₃ prefix carrying its anchors and endpoints. That construction gives no critical density in the new block. The root problem still asks for an obstruction compatible with the recurrence over consecutive critical scales.
