# A fourth-moment obstruction for arbitrary active support

Consider a finite positively weighted bipartite tournament. Normalize the threshold to one and write \(A,B\) for the two part masses and \(L=A+B\). For a vertex \(v\) write \(U_v\) for its outgoing mass, \(r_v=(1-U_v)_+\), and \(e_v=(U_v-1)_+\). Define
\[
Z=\sum_vp_vr_v,\quad D=\sum_vp_vr_v^2,\quad
T=\sum_vp_ve_v,\quad E=\sum_vp_ve_v^2.
\]
Use part subscripts for the corresponding restricted sums. Let \(M\) be the total mass of missing triples in any cover of all alternating directed squares. Let \(Q\) be the total mass of such squares, counting each four-point set once.

**If \(A,B\ge1\), all \(U_v\le1\), and \(Z\le1\), then**
\[
3D+8M\ \ge\ 4(1-Z)^2+
\left(3-\frac{2AB}{L}\right)D+
\frac2L(BZ_A^2+AZ_B^2).
\tag{1}
\]
In particular \(3D+8M>1\) if \(Z<1/2\). This holds for arbitrary support sizes. The support-minimal stationary reduction gives \(P=3D+8M=2Z<1\) and both part masses greater than one. Every such counterexample must therefore have at least one vertex with \(U_v>1\), in addition to the requisite strictly active vertices.

## Counting alternating squares

For same-side vertices \(i,j\) in the part of mass \(A\), let \(x_{ij}\) be the opposite mass with \(i\to v\to j\). Put \(s_{ij}=x_{ij}+x_{ji}\). Since \(x_{ij}-x_{ji}=U_i-U_j\),
\[
8Q=\sum_{i,j}p_i p_j\{s_{ij}^2-(U_i-U_j)^2\}.
\tag{2}
\]
Indeed each pair \(i<j\) contributes \(p_i p_jx_{ij}x_{ji}\) to \(Q\). Counting the two directions of the symmetric difference at each opposite vertex gives
\[
\sum_{i,j}p_i p_js_{ij}=2\sum_{v\in B}p_v U_v(A-U_v).
\tag{3}
\]
The terms with \(i=j\) vanish in both identities.

If all \(U_v\le1\), the last sum without its factor two is at least \((A-1)(B-Z_B)\). The edge-mass identity \(AB=L-Z\) yields
\[
(A-1)(B-Z_B)=A(1-Z)+(A-1)Z_A\ge A(1-Z).
\]
Weighted Cauchy-Schwarz in (3) and the variance identity for the residuals in the first part now give
\[
8Q\ge4(1-Z)^2-2A D_A+2Z_A^2.
\tag{4}
\]
The assumption \(Z\le1\) licenses squaring the displayed lower bound. Interchanging parts gives the second estimate. Average the first with weight \(B/L\) and the second with weight \(A/L\).

Each of the four triples in an alternating square is a directed two-edge path. For a fixed path \(u\to v\to w\), every vertex completing its square is an out-neighbour of \(w\). Its total completion mass is at most \(U_w\le1\). Charging squares to all their missing path triples therefore yields \(Q\le M\). Combining this with (4) proves (1). Since \(AB=L-Z\le L\), the coefficient of \(D\) in (1) is at least one.

## Quantifying uncapped outdegrees

For general \(U\), one retains \(AB=L-Z+T\). Set
\[
W_B=\sum_{v\in B}p_v e_v(A-U_v)\ge0.
\]
There is an exact identity
\[
\sum_{v\in B}p_v U_v(A-U_v)
=A(1-Z)+(A-1)Z_A+T_A+Z_B-D_B+W_B.
\tag{5}
\]
Expand \(U_v=1-r_v+e_v\), use \(r_ve_v=0\), and substitute the edge-mass identity. All terms after \(A(1-Z)\) are nonnegative for \(A\ge1\). Equation (2) consequently gives, when \(Z\le1\),
\[
8Q\ge4(1-Z)^2-2A(D_A+E_A)+2(T_A-Z_A)^2.
\]
The same proof works for the opposite part.

Let \(M_v\) be the missing-pair marginal at \(v\). The completion capacity of a missing path is at most one plus the excess at its terminal vertex. Summing over missing paths bounds
\[
Q\le M+\sum_v p_v e_v M_v.
\]
At the support-minimal stationary point, \(8M_v=6I_v-3r_v^2\), where \(I_v=\sum_{u\to v}p_ur_u\). Thus \(8\sum_v p_v e_v M_v=6J\) with \(J=\sum_vp_v e_v I_v\). This equality uses \(r_ve_v=0\).
Put \(F=AB/L\) and \(\Delta=1-2Z>0\). Substituting \(8M=2Z-3D\) and taking the same opposite-mass weighted average as above gives the universal necessary condition
\[
\Delta(3+\Delta)+(3-2F)D
+\frac2L\bigl(B(T_A-Z_A)^2+A(T_B-Z_B)^2\bigr)
\le 2FE+6J.
\tag{6}
\]
Here \(J\le Z_A T_B+Z_B T_A\) and \(E\le (\max_v e_v)T\). In particular if \(F\le3/2\), then
\[
\Delta(3+\Delta)\le (2F\max_v e_v+6Z)T.
\]
The general condition measures the excess needed in a putative counterexample. It does not exclude arbitrarily large excess.

## Exact diagnostic

Run \(\texttt{node fourth_moment_check.mjs}\). The integer diagnostic independently enumerates weighted oriented matrices on two-by-two, two-by-three, and three-by-three parts. For each matrix it enumerates all alternating four-sets, computes the minimum missing-triple cover cost, and directly verifies both ordered-pair identities, the weighted Cauchy bound, and the general excess identity (5), in their integer threshold-scaled form. It checks every eligible capped threshold against (1) and counts strict half-moment examples. The argument above is dimension-independent and does not depend on that finite diagnostic.
