# Quantitative surplus range of the straightened finite row

Write \(\Lambda=\log(2k)\), \(L=\log(2\Lambda)\), \(\beta=(n-k)/n\), \(u=kz/(mn)\), and assume \(m\ge n\ge k\). There are absolute positive constants \(c,C\) such that the full natural matching disk is zero-free if
\[
       \beta\le\frac{c}{\Lambda L},\qquad m\ge Ck\Lambda^2 L.
\]
In the part of this disk with \(|1-u|\le c/(\Lambda^2 L)\), the weaker assumption \(m\ge Ck\) suffices. 

In [the straightened-row proof](STRAIGHTENED_FINITE_ROW.md) keep the same \(D=\lceil d_0\Lambda\rceil,\ N=\lceil n_0\Lambda\rceil\). Replace its \(Q\) by \(Q=C_Q\Lambda L\), keeping \(J=\lceil(b+D)Q\rceil\), \(b=n-k\). Choose \(C_Q\) large after the fixed strip, degree and approximation constants, then choose \(c\) sufficiently small. Indeed, if \(\beta\le c/(\Lambda L)\), then \(bQ\le 2c C_Q k\), so \(2J+2<k/2\) for large \(k\). On the construction segment \(|g/z|+d|G_d/z|\le C'/Q\) as before, since \(b/J\le1/Q,\ b/k\le 2cC_Q/Q\), and \(|1-u|\le c/(\Lambda^2 L)\). The absolute \(C'\) can be kept identical by taking \(cC_Q\) sufficiently small. The strip expenditure is
\[
 O(ND/J+N\log(2D)/Q).
\]
The first term is \(O(N/Q)=o(1)\), while the second can be made less than the retained analytic clearance by choosing \(C_Q\) sufficiently large. The residual estimates need only the same orders \(D,N\) proportional to \(\Lambda\); the polynomial factor allowed when cancelling the physical \(g\) is still more than sufficient.

In the integer relaxation window \(J<j\le2J\), the pole condition gives \(J|1-u|\le C(b+D)/\Lambda+1\le C'(b+1)\). Every column and chart estimate in the original proof follows with the same kind of absolute constants. The low incoming modes are bounded after relaxation by \(\sum_{\ell\ge1}(C J)^\ell e^{-c_1 J\ell/(b+1)}=o(1)\), since \(J/(b+1)\ge Q\) and \(Q/\Lambda\to\infty\). Higher incoming modes and the source residuals have the same bounds as before. This proves the linear threshold in the stated cap.

In its complement inside the disk, \(j|\gamma_j|\le C/|1-u|\le C'\Lambda^2L\) and \(dS_{j,d}/j\le9\). The degree-one bound at \(\beta\le1/2\) is absolute. The original finite-log scalar majorant and labelled-set deletion give the full-disk threshold above. Bounded ranks are handled by increasing the absolute constant.

As one immediate consequence of this lemma and [the compensated endpoint theorem](UNIFORM_POLYLOG_FULL_DISK.md), the full disk holds for all \(m\ge n\ge k\) if \(m\ge C k\Lambda^4 L^3\). Indeed the complementary surplus range \(\beta\ge c/(\Lambda L)\) has \(k\Lambda\beta^{-3}\le C k\Lambda^4 L^3\).
