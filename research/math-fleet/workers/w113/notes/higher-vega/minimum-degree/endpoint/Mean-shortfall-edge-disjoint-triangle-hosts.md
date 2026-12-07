# Approximate homomorphisms to hosts with edge-disjoint triangles at small mean degree shortfall

Let \(G\) be a finite triangle-free graph with positive weights of total mass one. Write \(D=\sum_v w_v(1/3-d_G(v))_+\) and \(\beta(G)\) for its minimum unordered edge mass on a physical half. Suppose vertices of total weight \(1-\rho\) have been assigned \(m\)-subsets of \([3m]\) in such a way that originally adjacent assigned vertices receive disjoint sets. This is a partial homomorphism to the Kneser graph \(KG(3m,m)\), or a partial \(m\)-fold coloring in \(3m\) colors. An ordinary \(m\)-fold coloring has \(\rho=0\). No regularity, minimum degree or maximality is assumed.

Set
\[
 c=10^{-133},\ \eta=c/18,\ K=2+24/c,\quad
 Q_m=\binom{3m}{m},\ R_m=\binom{2m}{m},\quad N_m=Q_m K^{R_m/2},
 \quad D_N=\lceil(N+1)^{(N+1)/2}\rceil.
\]
If
\[
 \rho+2\sqrt D\ \le\ H_m
   :=\min\{\eta,(12{,}000{,}000D_{N_m})^{-1}\},
\]
then \(\beta(G)\le1/50\). For a partial coloring with violation edge mass \(\epsilon\), one sufficient scalar condition is
\[
                  \rho+2\sqrt{D+2\epsilon}+\epsilon\le H_m.
\]
An edge violates the coloring if both endpoints are assigned intersecting sets. In particular the theorem applies to graphs of fractional chromatic number at most three with a specified \(m\)-fold coloring witnessing that fact.

The more general host statement is as follows. Let \(F\) be any finite simple graph in which each edge lies in at most one triangle. Let \(M=|V(F)|\), let \(r\) be the largest number of host triangles through one vertex, and put \(N=MK^r\) with \(K=2+24\cdot10^{133}\). A partial vertex map into \(F\) may leave mass \(\rho\) unassigned. Let \(\epsilon\) be the unordered mass of original edges with both endpoints assigned whose two images are not adjacent in \(F\). The condition
\[
 \rho+2\sqrt{D+2\epsilon}+\epsilon\ \le\
 \min\{10^{-133}/18,\,(12{,}000{,}000D_N)^{-1}\}
\]
implies \(\beta(G)\le1/50\). The host itself may contain triangles, including many triangles meeting at one vertex. In a triangle-free host it suffices to take \(N=M\).

**Degree cleanup.** First take \(\epsilon=0\). Put \(t=\sqrt D\), and remove unassigned vertices and vertices of degree below \(1/3-t\). Their total mass \(\tau\le\rho+t\) by Markov's inequality. If \(D=0\), no vertices of positive mass have degree below one third. The remaining graph on \(U\) has pointwise degree at least \(1/3-t-\tau\) in the *original total-mass units*. Denote \(b=t+\tau\le H_m\).

**Completion inside the prescribed colors.** Starting from \(G[U]\), add an edge between two disjoint label sets whenever doing so preserves triangle-freeness, until no such addition is possible. This finite supergraph \(H\) on \(U\) continues to have the original \(m\)-fold coloring. Every nonadjacent pair \(x,y\) in disjoint types has a common neighbor \(z\) in \(H\), since otherwise the pair itself was an allowed addition. Every such \(z\) has exactly the complementary type \([3m]\setminus(A(x)\cup A(y))\).

If any such pair has codegree at most \(c\), take one common \(z\). The \(H\)-neighborhoods of \(x,y,z\) are individually independent. The neighborhood of \(z\) is disjoint from both other neighborhoods, since \(xz,yz\) are edges. The three sets therefore cover at least \(3(1/3-b)-c=1-3b-c\) of the *original* mass. Removing overlaps from the second set makes three independent color classes in \(H\), hence also in \(G[U]\). Give all remaining original vertices arbitrary colors. The total monochromatic edge mass in \(G\) is at most \(3b+c\), because each remaining edge has an endpoint in the uncovered mass. Now \(D+2(3b+c)\le10^{-132}\), so the [integrated three-color theorem](Integrated-three-color-window.md) gives the asserted physical half.

**The alternative gives actual twins on the retained graph.** Every nonedge of \(H\) between disjoint types thus has codegree greater than \(c\). No bound is needed on the codegree of vertices sharing a color. For a complementary occupied triple \(A,B,C\), an outside type can be disjoint from at most one of these three. If \(o_i\) is the mass of compatible outside types for \(i\), then \(\sum o_i\le1-\tau-\sum w_i\). Choose \(L_i\le1/3-o_i\) with \(\sum L_i=\sum w_i\). Every vertex of \(i\) has degree inside the triple at least \(L_i-b\). The [paired-coordinate packing](Uniform-measured-marked-coverage.md) therefore applies in original mass units. It only queries codegrees of pairs in disjoint normal types: a missing \(A,B\) dyad has its common neighbors in \(C\), and a distinguishing \(C\) point forces a \(B\)-row difference at least \(c\). Each complementary unordered pair needs at most \(K\) codes. Nonedges between intersecting types and complete joins to a site with empty complement are fixed. Two vertices in \(U\) with equal codes have exactly the same neighborhood on all of \(U\), so \(H\) has an actual triangle-free twin quotient with at most \(N_m\) vertices. No classification of neighborhoods of removed vertices is used.

**Transfer to the original physical graph.** Suppose \(\beta(G)>1/50\). Normalize \(U\) to unit mass and keep all the added \(H\) edges. Removal and renormalization change the distribution by \(\tau\) in total variation; clipping and replenishing a half changes its edge mass by at most \(\tau\). Adding edges can only increase its minimum. Thus the normalized \(H\) has half minimum greater than \(1/50-\tau\), and minimum degree at least \(1/3-b\). The [bounded-host inverse](../Below-one-third-bounded-hosts.md) gives a five-cycle homomorphism on all of \(H\). Deleting from \(G\) all edges incident to removed vertices, of total unordered mass at most \(\tau\), therefore leaves a graph mapping into \(C_5\). The [degree-free five-cycle restoration](../Mean-shortfall-local-density.md) with deletion at most \(10^{-6}\) gives \(\beta(G)\le1/50\), a contradiction.

If the initial coloring has violations, first delete them to obtain \(F\) with \(D_F\le D+2\epsilon\). Run the same construction there using \(t=\sqrt{D+2\epsilon}\). In the three-class branch the original coloring can pay \(\epsilon\) additional monochromatic mass. In the bounded-host branch \(\beta(H)\ge\beta(G)-\tau-\epsilon\), and the original deletion into \(C_5\) costs at most \(\tau+\epsilon\). Under the displayed scalar condition \(b+\epsilon\le H_m\), \(\tau+\epsilon\le H_m\) and \(D+2(3b+c+\epsilon)\le H_m^2+6H_m+2c<10^{-132}\), which suffice for both transfers.

**Proof for the general host.** Use the partial \(F\)-map in the same cleanup and complete only between adjacent host sites. A missing compatible \(A,B\) pair must be blocked by a physical common neighbor, and this neighbor can occupy only the unique host site \(C\) completing the triangle \(ABC\). If there is no such occupied site, the \(A,B\) join is complete. A site outside a host triangle \(ABC\) can be adjacent to at most one of \(A,B,C\), since two adjacencies would put one of its edges in a second triangle. These are precisely the two host properties used in the local degree sum and the paired-coordinate separation. There are at most \(r\) pairs of other sites from triangles through a given site. Hence \(MK^r\) bounds the number of true twin classes of the retained physical supergraph. All neighborhood coloring and capacity transfer steps above apply to this graph in the original mass units. The Kneser specialization has \(M=Q_m\) and \(r=R_m/2\); a normal site's \(R_m\) disjoint partners split into complementary pairs.

**Application to arbitrary marked sequences.** For any \(3m\) original positions, possibly repeated, let \(\kappa\) be the mass of vertices seeing more than \(m\) positions, and \(u\) the positive part of one third minus the *average* of the \(3m\) marked degrees. Every vertex seeing precisely \(m\) positions receives that set of labels. Each label is an original neighborhood and hence independent. The incidence sum gives \(\rho\le3mu+(2m+1)\kappa\) as in [uniform measured witnesses](Uniform-measured-marked-coverage.md). Thus
\[
                   3mu+(2m+1)\kappa+2\sqrt D\le H_m
                   \quad\Longrightarrow\quad \beta(G)\le1/50.
\]
Individual marked degrees may vary by arbitrary amounts. In a counterexample this excludes every marked tuple with the stated average and upper-tail mass, including tuples containing exceptional vertices.

The improved Kneser host bounds have respectively 405, 1,346 and 4,707 decimal digits at \(m=2,3,4\). The 41 terminal [rounded nine-mark support masks](Nine-nearcubic-marks.md) have at most 18 sites and at most three relevant triangles through any one site; there the bound \(18K^3\) has 405 decimal digits.

[Finite completion and neighborhood checks](verify_kneser_mean.mjs) · [Replay](kneser-mean-replay.json).
