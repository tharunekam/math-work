# A quadratic deficit and a physical neighbourhood of the 49-generator cone

Let \(Q\) denote the convex hull of the 49 normalized original C298 generators in `Pole-298-final49-face.md`. For every \(v\in Q\), the minimum unordered energy \(\beta(v)\) of a half satisfies
\[
 \beta(v)\le \frac1{50}-\frac1{80}\left(\frac25-v(N(15))\right)^2.
\]
Every probability weighting \(w\) of the sixteen-site physical graph with \(d_{\rm TV}(w,Q)\le 1/25000000000\) satisfies \(\beta(w)\le1/50\). Equality holds exactly for the complete balanced pentagon on its positive support. The perturbed weighting can leave every price chamber used in constructing the certificate. Away from the sharp hyperplane the collar is larger. For each \(v\in Q\), every physical vector at TV distance strictly smaller than \((2/5-v(N(15)))^2/40\) has a strictly sparse half, by the moment bound and the same Lipschitz estimate. For example, when \(v(N(15))=7/20\) this radius is \(1/16000\). Both conclusions apply to perturbations in all physical directions.

## The seventeen physical outcomes

Use the original fifteen equiprobable root policies in `pole-298-final49-equality.json.gz`. Replace the selected doubled halves on original generators 10631, 11157 and 11484 using `pole-298-rank14-moment.json`. The conditional probabilities within each original ticket sum to one. Seventeen resulting assignments have positive probability. For a primitive generator \(v_i\) of total mass \(M_i\) and its assigned doubled half \(z_i\), the checker verifies every coordinate bound \(0\le z_i\le2v_i\) and \(\sum z_i=M_i\). Write \(A\) for the physical adjacency matrix and \(d_i=2M_i-5v_i(N(15))\). Each \(d_i\) is nonnegative. The 1,225 integer checks establish, for every unordered pair including diagonals,
\[
 4M_i M_j-25\mathbb E[z_i^TAz_j]\ \ge\ 8d_i d_j/80.
\]
The minimum coefficient among pairs with \(d_i d_j>0\) is exactly \(1/80\) for this law. Taking any common convex combination of normalized input sites and normalized assigned halves, expanding its unordered energy and averaging gives the displayed deficit. This remains valid on all faces of \(Q\). The short verification uses only the Python standard library and the original regenerated graph file.

## From the moment bound to an ambient neighbourhood

Put \(e=1/25000\), \(g=2e^2/80=1/25000000000\), \(b=1/175\). Choose \(v\in Q\) within total variation \(g\) of \(w\). Suppose \(\beta(w)\ge1/50\). The sparse-half minimum is \(1/2\)-Lipschitz in total variation: clip a half at the new capacities and refill the lost mass, at most the total variation, with marginal energy at most \(1/2\). The preceding certificate gives
\[
 \kappa=1/50-\beta(v)\in[0,g/2],\qquad \delta=2/5-v(N(15))\in[0,e].
\]
All class masses in the rest of this paragraph are taken at \(v\). Reuse the physical partition
\[
 X=\{9,11,14\},\quad Y=\{13\},\quad Z=\{6,7\},\quad T=\{8,12,15\},\quad H=\{0,1,2,3,4,5,10\}.
\]
The sets \(I=X\cup Y\), \(J=X\cup Z\), \(K=Z\cup T\) have equal mass throughout \(Q\), and \(I\) has maximum independent mass in C298. Put \(R=1/2-v(I)=1/10+\delta\), \(x=v(X)=v(T)\), \(y=v(Y)=v(Z)\). Then \(v(H)=2R\). The two three-site bipartition sides of \(H\) each have mass at most \(R\); site 10 is isolated within \(H\). Each side can be filled to \(R\) with site 10. Adding such a fill to \(Y\) is independent, so \(x\ge R\). In particular the \(J\)-half can be filled completely from \(T\). The original price inequality \(y\ge 2/5-2R\) gives \(x\le1/5+\delta\). The \(J\)-half has cost at most \(Rx\), so \(x\ge(1/50-\kappa)/R\ge1/5-2\delta-10\kappa\). Hence
\[
 1/5-3e\le x\le1/5+e,\qquad 1/5-2e\le y\le1/5+2e .
\]

For disjoint sets \(C,D\), denote their total missing cross-edge mass by \(M_{CD}\). A proportional \(T\)-fill added to \(J\), and the two independent side-fills of \(H\) added to \(I\), give
\[
 M_{XT}\le (x/R)B,\qquad M_{XH}\le2B,\qquad
 B=(1/10+e)(1/5+e)-1/50+e^2 .
\]
Here \(B\) bounds \(Rx-\beta(v)\). The two \(H\)-fills count every missing pair exactly once since site 10 sees all of \(X\). We have \(B<b^2\). If two sites of masses at least \(b\) in \(X,T\) miss an edge, use a \(J\)-fill taking at least \(b\) from the specified \(T\)-site. The resulting cost is at most \(Rx-b^2<\beta(v)\), impossible. The same reasoning using the appropriate \(H\)-side fill gives complete adjacency of the heavy sites across \(X,H\).

Choose a positive \(X\)-site with probability proportional to its mass. Its expected missed mass in \(T\), plus one twentieth of that in \(H\), is at most
\[
 \frac{((1/5+e)/(1/10)+1/10)B}{1/5-3e}<16e/5 .
\]
Thus one pivot misses at most \(16e/5\) in \(T\) and at most \(64e\) in \(H\). Its neighbors \(H_*\) in \(H\) are independent, are anticomplete to its neighbors in \(T\), include site 10, and contain every heavy \(H\)-site since \(64e<b\). If there were a missing pair between heavy sites of \(H,Z\), fill \(K\) with \(R\) from \(H_*\), including at least \(b\) at the specified site. There is sufficient mass because \(2R-64e>R\). The half would cost at most
\[
 (1/10+e)(1/5+2e+16e/5)-b^2 < 1/50-e^2\le \beta(v),
\]
another contradiction.

The five sets of heavy sites \(X_b,T_b,Y,Z_b,H_b\cup\{10\}\) are therefore independent classes, completely joined in cyclic order. All nonconsecutive edges are absent by the original adjacency table and triangle-freeness. In particular \(X_b\) has positive mass and supplies a common neighbor for \(T_b\) and \(H_b\cup\{10\}\). Their respective class masses are at least \(1/5-3e-3b,1/5-3e-3b,1/5-2e,1/5-2e-2b,1/5-6b\). Each bound is at least \(29/175\). At \(w\), each class loses at most \(g\), and \(29/175-g>19/115\). The original degree-free physical thick-core theorem at commit **ab193554dc168e53c14ac59281f02310ee8cff73** gives the ambient inequality and exact equality criterion.
