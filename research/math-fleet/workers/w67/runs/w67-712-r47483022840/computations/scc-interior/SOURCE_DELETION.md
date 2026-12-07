# Deleting small source sets and the mixed two-source case

Use the notation \(U_v,D_t,L,M\) of LOCAL_CLIPPED_COVER.md. The source of a selected directed path \(u\to b\to v\) is \(u\). Selected triples that belong to no alternating directed square may be discarded. All claims below refer to paths with positive weights.

**Deletion bound.** Suppose \(B\ge t>0\), \(0<\tau\le1\), and there are sets of A and B vertices of total mass at most \((1-\tau)t\) in each part whose union meets every selected AAB face with source mass below \(3\tau t/4\). Restrict to the complement and set \(t'=\tau t\). Every surviving vertex loses at most the deleted opposite-part mass in its outgoing mass. Consequently \(D_{t'}'\le D_t\), the remaining B mass is at least \(t'\), and \(M'\le M\). All surviving AAB sources weigh at least \(3t'/4\). The clipped prefix estimate with \(K=6\) gives
\[
 3D_t+8M \ge 3D_{t'}'+8M'\ge 2(t')^3.
\]
In particular \(\tau=4/5\) permits deletion mass \(t/5\) from each part and gives \(128t^3/125>t^3\). This argument also allows deleting sinks or middle vertices to meet the specified faces.

More generally, if deleting one part's sources of total mass \(x<t\) leaves every surviving AAB source with mass at least \(p\), put \(t'=t-x\), \(K=\min(6,8p/t')\). The bound is \(3D_t+8M\ge(t')^3(K/2-K^2/36)\). This is obtained with the source-only construction of ATOM_TRADEOFF.md. If no AAB faces remain use \(K=6\).

**Source-marginal bound.** For \(0\le\alpha\le3/4\), set \(K=8\alpha\) and
\[
 P_A(\alpha)=\sum_{\text{selected AAB }u\to b\to v}
          p_b p_v(\alpha t-p_u)_+.
\]
Prescribe the clipped row price \(c_v=8\min(1,\alpha t/U_v)\), with price eight when \(U_v=0\). Converting an AAB face through its sink costs at most \(8\alpha t p_b p_v\), hence at most \(8p_u p_b p_v+8p_b p_v(\alpha t-p_u)_+\). By the prefix bound, for \(B\ge t\),
\[
 3D_t+8M+8P_A(\alpha)\ge t^3(K/2-K^2/36).
\]
At any strict violation with \(B\ge t\), this implies \(P_A(1/2)>5t^3/72\), \(P_A(3/5)>19t^3/200\), and \(P_A(3/4)>t^3/8\). The analogous conclusions apply to ABB and \(A\ge t\). Taking into account which vertices actually complete a face, and the positive moment terms in ATOM_FLOOR.md, can only strengthen these necessary inequalities.

**A structural class valid with arbitrary atom weights.** If all selected AAB faces have at most one distinct source and all selected ABB faces have at most one distinct source, then the mixed coefficient-eight bound holds for every choice of finite weights. More generally, any unrestricted positive-weight stationary counterexample must have at least two light sources in one of its parts, where a light source has weight below \(3t/4\).

For the structural statement assume a strict violation, normalize \(t=1\), and minimize \(P=3D_1+8M\) over the weights on this fixed orientation with \(L\ge1\). Clipping each weight above one to one cannot increase \(P\): all affected neighbour residuals are already zero and remain zero, and its own summand and all incident face costs weakly decrease. Clipping also keeps \(L\ge1\) if some weight was above one. Thus a compact unit-cube minimizer exists and is also minimal on the unbounded nonnegative domain. On \(L=1\) the two-mass Jensen bound precludes \(P<1\). Remove zero atoms; every remaining square still has its original covering face, and deleting such vertices preserves the source-count hypothesis. All remaining coordinate derivatives of \(P\) vanish at the minimum, even for a weight equal to one, by the preceding global clipping comparison.

With \(r_v=(1-U_v)_+\), define \(Z_A=\sum_{a\in A}p_a r_a,\ Z_B=\sum_{b\in B}p_b r_b\). The radial derivative gives \(P=2(Z_A+Z_B)<1\); as in BLOCK_SPARSIFICATION.md, both part masses exceed one. For every \(u\in A\), let \(M_u=\sum_{f\ni u}\prod_{z\in f\setminus\{u\}}p_z\) be its missing-face marginal. Coordinate stationarity gives
\[
 8M_u=6\sum_{b\to u}p_b r_b-3r_u^2\le6 Z_B .
\]
The same identity applies with the sides exchanged.

If at most one AAB source is lighter than \(3/4\), such a source \(u\) must exist since \(P_A(3/4)>1/8\). Its weight \(x\) exceeds \(1/5\); otherwise deleting \(u\) meets every selected AAB face with source weight below \(3/5\), and the deletion bound applies. From \(P_A(3/5)>19/200\), \(x<3/5\) and
\[
 19/200 < P_A(3/5)\le(3/5-x) M_u
   \le (2/5)(3/4) Z_B=3 Z_B/10.
\]
Thus \(Z_B>19/60\). If at most one ABB source is lighter than \(3/4\), we likewise get \(Z_A>19/60\), contradicting \(Z_A+Z_B<1/2\). The same stationary argument applies to unrestricted minimizers of other fixed square-cover topologies. For the global structural assertion, the at-most-one-source assumptions are on the fixed paths and are preserved by minimization; the claim about light sources alone is a necessary condition at a stationary violation.
