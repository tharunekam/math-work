# Effective cutoff \(2^{160}\) for the Toeplitz permanent comparison

For \(n\ge2^{160}\) and every permutation \(f\) of the positive distances fixing zero, set \(D_{ij}=|i-j|\), \(A_{ij}=f(|i-j|)\), \(L=\sum_{d=1}^{n-1}(f(d)-d)^2\). Then
\[
      \log(\operatorname{per} A/\operatorname{per}D)\ \ge\ L/(256n^2).
\]
An all-orders proof must also cover the remaining intermediate dimensions. This manuscript uses the finite capacity, scaling, polarization and pair-kernel identities from effective-band-permanent-cutoff.md and the two companion notes natural-scaling-and-gaussian-bound.md and centered-omitted-minors.md.

The natural Gaussian comparison settles \(L\ge30n^2\). Assume \(0<L<30n^2\), put \(z=\sqrt L/n\), \(\tau=\sqrt{L/n}\). Along the segment \(D+t(A-D)\) put \(S=U A_t U,\ B=J-S,\ G=|B|,\ M=UU_0^{-1}\). The original finite scaling argument gives \(\|(\log U)'\|_\infty\le2^{29}z/\sqrt n,\ \|S'\|_F\le2^{36}z/\sqrt n\). Thus \(\|M-I\|_{\rm op}<1/1000,\ \|S-S_0\|_F<1/1000\). By the central scaling bound,
\[
   0.7/n<u_i<2.7/n,\quad \max S_{ij}<8/n,\quad
   \|G\|_{\rm op}<39/40,\quad {\rm tr} G^2<1.01,\quad \beta_i<3/\sqrt n.
\]
For the middle bounds use \(J-S_0\succeq0\), trace one, operator norm at most \(19/20\). For the last, \(\beta_i^2\le (B^2)_{ii}\le\sum_j S_{ij}^2\).

Write \(S=M S_0 M+E,\ E=t U(A-D)U\). Then \(\|E\|_*\le\sqrt n\,\|E\|_F\le \sqrt2(2.7)^2z<10.4z\). The natural \(S_0\) has nuclear norm 2: its sole positive eigenvalue is 1 and its trace is zero. Therefore \(\|M S_0M-S_0\|_*<0.005\), giving \({\rm tr}G\le1.01+10.4z<58\).

For the natural row overlap, both scale entries in each weight are at least \(3/(4n)\). For two sites the sum over all columns of the smaller distance is at least \(n^2/8-1/2\): split the sites at the nearest of the two centres; among \(r\) integer points the sum of distances to one site is at least \(\lfloor r^2/4\rfloor\). Hence the overlap is at least \(9/128-9/(32n^2)\). In moving to \(S\), the absolute row-sum difference is less than \(0.002001+2(2.7)^2z/\sqrt n<0.0021\), using the positive stochastic natural rows and the raw changed row sum \(\le2\sqrt{nL}\). The common overlap drops by at most twice this difference and stays above \(1/16\). Thus the infinity and 1-norm inverse estimates for \(I+S\) are at most \(1/2+32<33\).

Take \(K=2^{11}\) in the centered omitted-minor estimate (its proof obtains the smaller constant 1224). With \(Q_{ij}=\operatorname{per} S_{\widehat i,\widehat j}/\operatorname{per}S,\ y_i=Q_{ii}-1\), the one-row equation gives \(\|y\|_1\le132 K\,{\rm tr}G\). The midpoint error of \(Q_{ij}\) from \((Q_{ii}+Q_{jj})/2\) is at most \(K(\beta_i+\beta_j)\). Hence for \(q_d=2\sum_{i<n-d}u_i u_{i+d}(Q_{i,i+d}-1)\) one has
\[
       |q_d|\le 2(2.7)^2(132+2)K\,{\rm tr}G/n^2
              \le 2^{11}K(1.01+10.4z)/n^2 .
\]
With \(\sum_d|f(d)-d|\le\sqrt{nL}\), the relative error in the derivative of log permanent versus log capacity, divided by \(L/n^2\), is at most \(2^{11}K(1.01/\tau+10.4/\sqrt n)\). For \(\tau\ge2^{29}\) this is less than \(1/64\).

For \(\tau\le2^{29}\), \({\rm tr}G<2\). In the one-row equation \(y=v-Sy\) we have \(|v_i|\le2K(\beta_i+\sum_j S_{ij}\beta_j)\le12K/\sqrt n\). Since \(\|y\|_1\le264K\) and \(\max S_{ij}<8/n\), it follows that \(|Q_{ij}-1|<2^5K/\sqrt n\). For pairs of deleted indices the diagonal approximation error is at most \(12K/\sqrt n\). The normalized two-row kernel has overlap at least \(1/256-8/n>1/258\) and row sum before normalization at least \(1-8/n\). In its equation the right-hand side norm is at most \(2(1/(1-8/n)-1)+24K/\sqrt n<25K/\sqrt n\). Its inverse infinity norm is at most \(1/2+516<2^{10}\). Therefore every two-row minor ratio differs from 1 by at most \(2^{15}K/\sqrt n=2^{26}/\sqrt n\).

Adjacent raw columns differ by at most \(n+4\sqrt{nL}<2^{32}n\) in 1-norm and by \(1+2\sqrt L<2^{31}\sqrt n\) pointwise. The scale identity \(1/u_j=\sum_i(A_t)_{ij}u_i\) gives \(|u_{j+1}-u_j|\le2^{37}/n^2\). The scaled column difference has 1-norm at most \(2^{40}/n\) and sup norm at most \(2^{35}/n^{3/2}\), by multiplying the raw differences by \(u_i u_j<8/n^2\) and the scale difference by \(u_i(A_t)_{ij}<2.7\). In the expansion of \(Q_{ij}-Q_{i,j+1}\) against the two-row minors, the constant part is bounded by the sup norm and the remaining part by the 1-norm times \(2^{26}/\sqrt n\). Thus
\[
 |Q_{ij}-Q_{i,j+1}|<2^{67}/n^{3/2}.
\]
For \(r_{ij}=u_i u_j(Q_{ij}-1)\), this gives \(|r_{ij}|\le2^{19}/n^{5/2}\) and \(|r_{ij}-r_{i,j+1}|\le2^{71}/n^{7/2}\). Each band difference uses at most \(n\) common starts and one extra endpoint. Hence \(|q_{d+1}-q_d|\le2^{73}/n^{5/2}\). Integrating a piecewise linear interpolant of \(q_d\) and using \(\sum_d[G_t(f(d))-G_t(d)]=0\) for its primitive bounds the derivative error by \(2^{72}L/n^{5/2}<L/(64n^2)\).

Integrating in \(t\) gives at least \(3L/(64n^2)-L/(64n^2)\) in both remaining cases. The identity profile has equality directly. All calculations use finite-dimensional matrices.
