# The weighted block inequality for arbitrary one-type covers

Let a finite weighted bipartite tournament have part masses \(A,B\), total mass \(L=A+B\), and positive vertex weights \(p_v\). Let \(U_v\) be its outgoing mass and let a selected family of path triples hit every alternating directed square. Let \(M\) be the weighted mass of the selected triples. If the selected triples all have two vertices in \(B\), or all have two in \(A\), then for every real \(t\ge0\) and every \(K\ge6\),
\[
 \boxed{t^3-(t-L)_+^3\le 3\sum_v p_v(t-U_v)_+^2+K M.}
\]
This holds for arbitrary finite support. It also holds if a cover of one indicated type is a subset of the selected family, by nonnegativity. The proof keeps the orientation fixed. All removed vertices are deleted by setting their weights to zero. The remaining selected faces are ordinary restrictions of the original family.

## Clipping and global minimization

The case \(t=0\) is immediate. Divide all weights by \(t>0\) and work at threshold one, writing \(r_v=(1-U_v)_+\), \(Z=\sum p_vr_v\), \(D=\sum p_vr_v^2\), \(P=3D+KM\). For \(0<L\le1\) every residual is \(1-U_v\), and \(\sum_v p_vU_v=AB\). Thus \(Z=L-AB\ge L-L^2/4\). Weighted Cauchy gives
\[
 3D\ge3L(1-L/4)^2\ge1-(1-L)^3
\]
because the difference is \(L^2(24-13L)/16\ge0\). The case \(L=0\) is immediate.

Suppose instead that some weighting of the fixed finite family has \(L\ge1,\ P<1\). Any coordinate above one can be clipped to one, preserving \(L\ge1\) and decreasing or preserving \(P\). Its incoming neighbours already have outgoing mass at least one before and after clipping. Its own variance term is linear nondecreasing in its weight, and the missing mass is likewise linear nondecreasing. Hence a global minimum of \(P\) on the full nonnegative cone restricted by \(L\ge1\) is attained: minimize on the compact set with every coordinate at most one, and use clipping to compare all other points. Its value is less than one. For every minimizing point, the preceding small-mass estimate implies \(L>1\).

At such a global minimizer, radially vary all weights by \(\rho\) near 1. This variation is feasible in both directions, including if some weights equal zero or one. Since \(s\mapsto(s_+)^2\) is continuously differentiable, the zero radial derivative gives \(3P-6Z=0\). Indeed the variance derivative is \(3D-6\sum p_vr_v U_v=9D-6Z\), and the missing derivative is \(3KM\). Therefore \(Z=P/2<1/2\). Since \(Z\ge L-AB\), the product \((A-1)(B-1)>1/2\). Both part masses exceed one: if only one did the product would be nonpositive, and if both were at most one, their sum \(L>1\) would imply \((1-A)(1-B)\le(1-L/2)^2<1/4\).

## Deleting maximal outgoing rows

Consider the case with only ABB selected faces. Pick \(b\) of maximum outgoing mass among positive-weight vertices of \(B\). The counting argument in BOTH_MISSING_TYPES.md, which uses no stationarity, gives
\[
 M_b\ge\sum_{a\to b}p_a(B-U_a)\ge B I_b
 \quad\text{whenever }B\ge1,\qquad I_b=\sum_{a\to b}p_ar_a .
\]
Here \(M_b\) is the missing marginal at \(b\). Explicitly, for each \(j\), the \(j\to a\to b\) middle class has mass at most that of \(b\to a\to j\), since \(U_j\le U_b\). Covering all squares with this pair by ABB faces requires selecting every middle of one of those two classes. Thus the selected marginal of this pair is at least its smaller mass. Summing over \(j\) proves the first bound.

Decrease \(p_b\) until it vanishes or \(B=1\). The \(B\)-row outgoing masses depend only on weights in \(A\), so \(b\) stays maximal. At all points in the decrease, the coordinate derivative satisfies
\[
 \partial_b P=3r_b^2-6I_b+K M_b\ge 3r_b^2+(KB-6)I_b\ge0.
\]
The same step has an elementary finite-difference proof. If the decrease is \(h\ge0\), then for every \(a\to b\) we have \(B'-U'_a=B-U_a\), \(0\le r'_a-r_a\le h\), and \(r'_a\le B-U_a\) since \(B'\ge1\). Hence \((r'_a)^2-r_a^2\le 2h(B-U_a)\). The own and missing terms fall by \(3h r_b^2+KhM_b\). Summing the changes gives \(P'-P\le-3h r_b^2+(6-K)hM_b\le0\).

The resulting weighting has cost at most the global minimum, hence exactly that minimum, and still satisfies \(L\ge1\) since the unchanged \(A>1\). Repeat with a remaining maximal row whenever \(B>1\). The finite process ends with \(B=1\), contradicting the fact proved above that every global minimizer has both masses greater than one. Swapping parts handles AAB-only covers. This proves the inequality for threshold one, and homogeneity of all terms supplies the stated general threshold.

## A formula in terms of the orientation

For \(i,j\in B\) let \(x_{ij}\) and \(x_{ji}\) be the masses of \(i\to a\to j\) and of the reverse path. Put
\[
 C_B=\sum_{\{i,j\}\subset B}p_i p_j\min(x_{ij},x_{ji}),
\]
with \(C_A\) defined symmetrically. These are exactly the minimum costs of the two one-type covers. The smaller class lower-bounds any cover available to this fixed pair, and taking every middle of the smaller class for each pair covers every square. The selection agrees with sorting the vertices of \(B\) by outgoing mass, because \(x_{ij}-x_{ji}=U_i-U_j\).

Accordingly \(\ F(t,L)\le 3D_t+6\min(C_A,C_B)\) for every finite weighted bipartite orientation, where \(F=t^3-(t-L)_+^3\) and \(D_t=\sum_v p_v(t-U_v)_+^2\).

Finally, suppose both types of faces are present, of masses \(M_{AAB}\) and \(M_{ABB}\). After keeping the ABB faces, the remaining path classes at a \(B\)-pair have masses \(x',y'\). Completing that pair to an ABB-only cover costs at most \(p_i p_j\min(x',y')\). Their surviving rectangles are all covered by the AAB faces, each with completion mass at most \(B\), so
\[
 \sum_{\{i,j\}\subset B}p_i p_j x'y'\le B M_{AAB}.
\]
Weighted Cauchy and \(\min(x',y')^2\le x'y'\) imply, with \(W_B=\sum_{\{i,j\}\subset B}p_i p_j\),
\[
 F(t,L)\le3D_t+6M_{ABB}+6\sqrt{B W_B M_{AAB}}.
\]
Therefore a strict violation at \(K=8\) requires
\[
 (M_{ABB}+4M_{AAB})^2<9 B W_B M_{AAB}
\]
as well as its part-swapped version. These transfer bounds apply directly at the supplied weighting with no local-minimum assumption.
