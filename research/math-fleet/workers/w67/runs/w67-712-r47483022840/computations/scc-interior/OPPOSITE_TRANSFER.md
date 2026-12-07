# Opposite-part mass transfer at a stationary counterexample

Normalize the threshold to one. Suppose a support-minimal stationary counterexample has objective \(P=3\sum_vp_v(1-U_v)_+^2+8M\), where \(M\) is the missing-triple mass. Let \(\Delta=1-P>0\), \(r_i=(1-U_i)_+\), \(N_i\) be the full incoming mass at \(i\), and \(B_i\) the mass of its strictly active predecessors. Let \(m_{ij}\) be the full missing-pair marginal.

For strictly active opposite vertices \(i\to j\), both endpoint transfers satisfy
\[
\begin{aligned}
\Delta&\le p_i^2\,[3(N_i+B_j-p_i)+6r_i-8m_{ij}],\\
\Delta&\le p_j^2\,[3(N_j+B_i+p_j)+6r_i-8m_{ij}].
\end{aligned}
\]
The first estimate transfers \(i\)'s full weight into \(j\), the second transfers \(j\)'s full weight into \(i\). In either case the expression inside brackets is positive and may be multiplied by the larger factor \(p_i\), respectively \(p_j\), since each coordinate is at most one.

To see this for a transfer from \(a\) to \(b\), let \(s=p_a\) and \(d=e_b-e_a\), and use the final weights \(p'_v=p_v+sd_v\). Put \(u_v=\mathbf1_{v\to b}-\mathbf1_{v\to a}\). The final outgoing mass of \(v\) is \(U_v+su_v\). For \(h(x)=(1-x)_+^2\), the error of the \(v\)-summand above its first-order approximation is
\[
p'_v\,[h(U_v+su_v)-h(U_v)+2r_vsu_v]-2d_vr_vs^2u_v.
\]
For \(u_v=-1\) the bracket is at most \(s^2\). For \(u_v=1\) it is at most \(s^2\mathbf1_{r_v>0}\). At \(u_v=0\) it vanishes. The two error statements follow directly by squaring on each side of the wall \(U_v=1\).

Since the vertices lie in opposite parts, their predecessor sets are disjoint. The last term of the error sums to \(2s^2r_{\rm tail}\), where the tail is the start of their connecting arc. The quadratic term from the missing-triplet polynomial equals exactly \(-8s^2m_{ab}\). The first-order change vanishes by stationarity. Hence
\[
P(p')-P(p)\le s^2\!\left(
3\!\sum_{v\to a}p'_v+3\!\sum_{\substack{v\to b\\r_v>0}}p'_v+6r_{\rm tail}-8m_{ab}
\right).
\]
When \(a\to b\) both endpoints are strict active, and the sums are \(N_a\) and \(B_b-s\). When \(b\to a\) they are \(N_a+s\) and \(B_b\). Transferring all mass deletes one support point, preserves total mass, and restricts the old cover to the remaining vertices. The proper-support bound \(P(p')\ge1\) proves the stated estimates.

The general nonstationary remainder inequality includes the derivative \(s(\partial_bP-\partial_aP)\) on the upper bound. Run \(\texttt{node opposite_transfer_check.mjs}\) for a direct integer check of the entire polynomial difference, its derivative, the endpoint masses and the positive-part wall.
