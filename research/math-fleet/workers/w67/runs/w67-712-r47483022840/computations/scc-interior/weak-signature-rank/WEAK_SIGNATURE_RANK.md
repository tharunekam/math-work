# Strict curvature on the kernel of the weak-active incidence matrix

In the coefficient-eight square-cover reduction, choose a positive counterexample of smallest support. Fix its finite orientation and selected cover, normalize \(t=1\), minimize \(S=3D+8M\) over nonnegative masses with \(L\ge1\), and then minimize \(L\) over those minimizers. Clipping masses at one as in REDUCTION.md gives the same minima on a compact set. \(S<1,\ L>1\), all coordinates are positive, and stationarity holds. Among these minimizers choose one with the largest number of residual walls \(U_v=1\). This integer maximum exists since there are finitely many vertices. All steps below use this single representative; no hypothesis on either part size is made.

For side A, let \(W\) be the 0/1 matrix with columns the A vertices and rows the B vertices with \(U_b\le1\). Its entry is one when \(b\to i\). Write \(M_{ij}\) for the sum of the opposite vertex weights over selected faces with same-side pair \(i,j\), and
\[
 Q_A(h)=\sum_{i<j} M_{ij} h_i h_j .
\]
Then
\[
 h\ne0,\ Wh=0\quad\Longrightarrow\quad Q_A(h)>0 .
\tag{1}
\]

Vary A weights by \(\epsilon h\), keeping B fixed. Every original weak-active B outgoing mass stays fixed, and the other B rows initially remain strictly above one. Every A outgoing mass stays fixed, so its original variance term is linear in its weight. Selected ABB mass is linear and selected AAB mass is quadratic. Stationarity cancels the linear term. On the whole interval for which positive weights and the old weak-active rows are preserved and no overflowing row crosses one, the exact objective is therefore \(S+8\epsilon^2 Q_A(h)\). Negative curvature contradicts the global minimum at arbitrarily small nonzero displacements. Suppose the curvature is zero. If \(\sum h_i\ne0\), a small displacement decreases total mass at unchanged score, contradicting the secondary minimum. Otherwise \(h\) has entries of both signs. Move along it until an A weight first reaches zero or a formerly overflowing B row reaches one. This happens at finite distance since some weight decreases. All old wall equations are preserved on both sides; total mass remains \(L>1\). A zero weight contradicts support-minimality by restriction. A new wall gives the same two minima and a larger wall count, another contradiction. This proves (1). Enlarging an individual coordinate past one is allowed in this argument, since clipping showed the unrestricted score minimum was already reached.

The same proof on the kernel of the *augmented* matrix \((W;{\bf1})\) needs no least-total-mass assumption. For a chosen stationary global minimum, one may maximize the wall count along minima having the same total mass and original strict-active sets. The flat continuation above preserves all original strict-active sets (a newly tight row is a wall, not strictly active). Thus the distinct-signature conclusion below applies to that stratum as well.

## Consequences

* The columns of \(W\) are distinct. Equal columns give \(h=e_i-e_j\), for which \(Q_A(h)=-M_{ij}\le0\). By strict-active domination, each A vertex is reached by at least one strict-active B vertex. If B has \(k_B\) strict-active and \(w_B\) wall vertices, then \(|A|\le(2^{k_B}-1)2^{w_B}\). In particular if \(k_A=2,w_A=0\) then \(|B|\le3\), within the previously covered three-by-arbitrary-support family. A maximizing-wall five-strict-active \(2+3\) residual needs a wall on the side with two strict-active vertices.
* In any A subset \(J\) containing no endpoints of a positive selected pair together, \(Q_A\) vanishes identically on vectors supported by \(J\). Its weak incidence columns are linearly independent by (1). Thus \(|J|\le\operatorname{rank}W\). In particular the A vertices which are not selected AAB sources number at most \(k_B+w_B\).
* Let \(\tau_A\) be the minimum cardinality of a cover of the selected A-pair graph by its vertices. Then \(|A|\le\tau_A+\operatorname{rank}W\). The symmetric inequalities imply that the total number of strictly overflowing vertices in both parts is at most \(\tau_A+\tau_B\), hence at most the total number of distinct selected sources. More sharply, the positive index of inertia of \(Q_A\) is at least \(|A|-\operatorname{rank}W\), and likewise for B.
* If four distinct columns satisfy \(W_i+W_j=W_k+W_l\), (1) for \(h=e_i+e_j-e_k-e_l\) yields \(M_{ij}+M_{kl}>M_{ik}+M_{il}+M_{jk}+M_{jl}\). Consequently two different unordered nonedges cannot have the same weak-signature sum. Shared-index collisions are already ruled out by column distinctness.

These conclusions constrain selected-pair incidence and possible residual-wall patterns at an extremal representative. They do not discard wall configurations from an unrestricted search. The standalone integer replay checks the exact two-sided second variation in 64,464 weak-incidence kernel directions on 1,033 matrices. This includes 7,535 negative directions forbidden at a minimum. Run node verify_weak_signature_rank.mjs.
