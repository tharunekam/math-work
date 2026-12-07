# Incoming residuals control fourth-moment excess charges

With the notation of FOURTH_MOMENT.md, define
\[
W_B=\sum_{v\in B}p_v e_v(A-U_v),\quad
J_B=\sum_{v\in B}p_v e_v I_v,\quad
I_v=\sum_{a\to v}p_a r_a.
\]
Then
\[
J_B^2\le(A-1)W_B\left(D_A-\frac{D_A^2}{Z_A}\right)
\tag{1}
\]
when \(A\ge1\) and \(Z_A>0\). If \(Z_A=0\), then \(J_B=0\). The two parts can be interchanged. Strictly inactive vertices are allowed on both sides.

For \(a\in A\), put \(Y_a=\sum_{a\to v}p_v e_v\). Interchanging the finite sums gives \(W_B=\sum_a p_aY_a\) and \(J_B=\sum_a p_a r_aY_a\). Weighted Cauchy-Schwarz gives \(J_B^2\le W_B\sum_a p_a r_a^2Y_a\). Every \(v\in B\) satisfies \(e_v\le A-1\). For \(r_a>0\),
\[
Y_a\le(A-1)U_a=(A-1)(1-r_a).
\]
Terms with \(r_a=0\) already vanish. Finally \(\sum_a p_a r_a^3\ge D_A^2/Z_A\) by Cauchy-Schwarz with weights \(p_ar_a\). This proves (1).

Write \(C_A=(A-1)(D_A-D_A^2/Z_A)\). For every \(b>0\),
\[
6J_B-bW_B\le 9C_A/b.
\tag{2}
\]
Indeed \(J_B^2\le C_AW_B\) and \(6J_B\le bW_B+9C_A/b\) by the arithmetic-geometric mean inequality. In the stationary reduction the side-cost bounds give \(Z_A,Z_B\ge Z/3>0\).
