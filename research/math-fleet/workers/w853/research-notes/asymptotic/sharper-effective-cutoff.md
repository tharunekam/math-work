# A smaller explicit cutoff for the Toeplitz permanent

Let \(D_{ij}=|i-j|\), \(A_{ij}=f(|i-j|)\), where \(f\) permutes the positive distances and fixes zero. Write \(L=\sum_{d=1}^{n-1}(f(d)-d)^2\). For every
\[
                  n\ge 2^{1024}
\]
the ratio of the two permanents satisfies \(\log(\operatorname{per}A/\operatorname{per}D)\ge L/(64n^2)\). In particular every nonidentity ordering in this range has a strictly larger permanent. The finite interval below this threshold remains part of the original problem.

Use the finite capacity inequality and scaled-minor identities from [the preceding proof](effective-band-permanent-cutoff.md). This note retains the signed Gaussian argument and tracks its constants separately at three displacement scales. All matrix norms below indicated by \(F,*,{\rm op}\) denote the Frobenius, nuclear, and spectral norms. Take \(n\ge2^{1024}\). If \(L\ge128n^2\), the finite inequality \(3L/(64n^2)-(20/19)\log20\) already implies the claim, since \((20/19)\log20<4\). Write \(z=\sqrt L/n\le\sqrt{128}\) in the remaining cases.

### Controlling the Gaussian factor

On \(A_t=D+t(A-D)\) use the symmetric Sinkhorn scaling \(U=\operatorname{diag}(u)\), \(S=UA_tU\), \(B=J-S\), with \(J_{ij}=1/n\). Use subscript zero for the natural endpoint. The preceding proof gives
\[
 \|(\log u)'\|_\infty\le 2^{29}z/\sqrt n,\qquad
 \|S'\|_F\le2^{36}z/\sqrt n .
\]
The first bound is the product of the displayed \(2^{18}\) inverse bound and \(2^{11}z/\sqrt n\) row-sum bound there. At this \(n\), integration gives \(\|S-S_0\|_F<1/1000\) and every \(u_i/u_{0,i}<1.001\). Since \(B_0\) is positive semidefinite with trace 1 and operator norm at most \(19/20\), we have \(\|B\|_{\rm op}<39/40\) and \(\|B\|_F^2<2\). The uniform row overlap \(2^{-16}\) and inverse bound \(2^{18}\) from the preceding proof also continue to hold.

At the natural endpoint put \(T_0=\sum_i u_{0,i}\). The finite capacity proof (Git blob 24841e113e05d75ab76de6ba4c3bafdca050aaf8) gives \(\max_i u_{0,i}\le 2T_0/n\). Its row-mean inequality at probability cap \(2/n\) gives \(u_{0,i}\le[T_0(n/8-1/(2n))]^{-1}\). Multiplying these two bounds and taking square roots gives \(u_{0,i}\le4/(n\sqrt{1-4/n^2})\). Consequently every interpolated scale satisfies \(u_i\le17/(4n)\).

Split \(S=C+E\), with \(C=UDU\) and \(E=tU(A-D)U\). Since \(\|A-D\|_F^2\le2nL\), one has \(\|E\|_F\le26z/\sqrt n\) and \(\|E\|_*\le26z\). The distance matrix has exactly one positive eigenvalue and trace zero, properties preserved here by diagonal congruence and the zero diagonal. Thus \(\|C\|_*=2\lambda_{\max}(C)\le2(1+\|E\|_F)\). It follows that
\[
        \operatorname{tr}|B|\le 3+52z/\sqrt n+26z.
\]
In particular the trace is below 298 throughout, below 30 for \(z\le1\), and below 4 for \(z\le2^{-100}\).

For \(0\le x\le39/40\) the power series gives \(-\log(1-x)\le x+4x^2\), since the quotient of the tail by \(x^2\) is increasing and \((\log40-39/40)/(39/40)^2<4\). The tilted Gaussian determinant therefore obeys \(\log\det(I-|B|)^{-1}<\operatorname{tr}|B|+8\). In the omitted-minor bound (1) of the preceding proof take \(K=4e^3\cdot40\det(I-|B|)^{-1}\) or any larger number. We may use
\[
 K=2^{456}\text{ throughout},\qquad K=2^{68}\ (z\le1),\qquad K=2^{32}\ (z\le2^{-100}).
\]
Only the Gaussian tilt uses the spectral gap \(1/40\). The stochastic inverse can use its earlier, weaker row-overlap bound.

### Integrated error at large and medium displacement

Write \(Q_{ij}=\operatorname{per}S_{\widehat i,\widehat j}/\operatorname{per}S,\ y_i=Q_{ii}-1,\ \beta_i=(|B|)_{ii}\), and \(q_d=2\sum_{i<n-d}u_i u_{i+d}(Q_{i,i+d}-1)\). The one-row expansion and (1) give \(\|(I+S)y\|_1\le4K\sum_i\beta_i<2^{11}K\), whence \(\|y\|_1\le2^{29}K\). Summing (1) directly along a single band gives \(\sum_{i<n-d}|Q_{i,i+d}-1|\le\|y\|_1+2K\sum_i\beta_i<2^{30}K\). The new scaling bound for \(u_i\) yields \(|q_d|\le2^{36}K/n^2\).

The derivative of log permanent minus log capacity is \(\sum_d(f(d)-d)q_d\). After division by \(L/n^2\), its absolute value is at most \(2^{36}K\sqrt{n/L}\). For \(L\ge n^2\) use \(K=2^{456}\) and \(\sqrt n\ge2^{512}\). For \(2^{230}n\le L\le n^2\) use \(K=2^{68}\) and \(\sqrt{L/n}\ge2^{115}\). Both bounds are strictly below \(1/64\).

### Small displacements

Assume \(0<L\le2^{230}n\). Here \(z\le2^{115}/\sqrt n<2^{-100}\), so use \(K=2^{32}\). Retain the coarser bounds \(u_i\le32/n,\ \max S_{ij}\le1024/n,\ \beta_i\le32/\sqrt n\) in the following estimates. For one-row minors \(|Q_{ij}-1|\le2^{40}/\sqrt n\). To see this, the preceding one-row equation now gives \(\|y\|_1\le2^{22}K\) since the trace is below 4. From \(y=v-Sy\) and \(|v_i|\le2K(\beta_i+\sum_jS_{ij}\beta_j)\), get \(|y_i|\le64K/\sqrt n+2^{33}K/n\le2^7K/\sqrt n\). Apply (1).

For two-row minors \(M_{RC}=\operatorname{per}S_{R^c,C^c}/\operatorname{per}S\) the error from the average of the two diagonal minors is at most \(128K/\sqrt n\). The pair kernel from the preceding proof has row sum at least \(1-1024/n\) and normalized overlap at least \(2^{-33}\). Consequently the right side of its diagonal equation has infinity norm at most \(2^9K/\sqrt n\), its inverse infinity norm is at most \(2^{35}\), and every \(|M_{RC}-1|\le2^{45}K/\sqrt n=2^{77}/\sqrt n\).

Adjacent columns of \(A_t\) have difference of 1-norm at most \(n+4\sqrt{nL}\le2^{118}n\) and entrywise difference at most \(1+2\sqrt L\le2^{117}\sqrt n\). From \(1/u_j=\sum_i (A_t)_{ij}u_i\) get \(|u_{j+1}-u_j|\le2^{133}/n^2\). In the scaled difference the two raw terms are multiplied by \(u_iu_j\le1024/n^2\) and \(u_i(A_t)_{ij}\le32\), respectively. The adjacent scaled columns therefore have difference of 1-norm at most \(2^{139}/n\) and max norm at most \(2^{128}/n^{3/2}\), using \(n\ge2^{1024}\) in the second bound.

Expand \(Q_{ij}-Q_{i,j+1}\) along the differing column as in the preceding proof. Its constant part is at most the scaled column max norm and its remaining part at most the scaled column 1-norm times \(2^{77}/\sqrt n\). Hence the difference is at most \(2^{217}/n^{3/2}\). For \(r_{ij}=u_i u_j(Q_{ij}-1)\), we obtain \(|r_{ij}|\le2^{51}/n^{5/2}\), and
\[
 |r_{i,j+1}-r_{ij}|
 \le (32/n)(2^{133}/n^2)(2^{40}/\sqrt n)
    +(1024/n^2)(2^{217}/n^{3/2})
 \le 2^{228}/n^{7/2}.
\]
Accounting for one endpoint and at most \(n\) common entries gives \(|q_{d+1}-q_d|\le 2^{230}/n^{5/2}\). The permutation identity for a primitive of the linearly interpolated \(q_d\) bounds the derivative error by \(2^{229}L/n^{5/2}<L/(64n^2)\). The identity permutation gives equality directly. Integrate the three displacement estimates and use the finite log-capacity gain \(3L/(64n^2)\) to conclude.

Source manuscripts and exact checks are in the worker branch. This argument proves the all-large range on paper. Its kernel formalization and the finite interval outside that range remain open.
