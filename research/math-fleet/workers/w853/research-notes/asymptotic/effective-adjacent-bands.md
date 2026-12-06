# Effective adjacent-band estimates at the natural vertex

Let \(C_{ij}\) be the natural cofactor of \(D_{ij}=|i-j|\), \(P_0=\operatorname{per}D\), and \(F_d=\sum_{0\le i<n-d}C_{i,i+d}\). For all \(n\ge10^{15}\) and \(1\le d<n-1\),
\[
 \frac{F_d-F_{d+1}}{P_0}\ \ge\ \frac4{9n^2}-\frac{3\cdot10^{14}}{n^3}>0 .
\]
Every actual adjacent transposition strictly increases the permanent at these orders. Both inequalities below have explicit constants; smaller orders are not resolved by this cutoff.

Use the natural symmetric Sinkhorn scaling \(S_{ij}=u_i u_j D_{ij}\). The finite capacity comparison (W853 24841e113e05d75ab76de6ba4c3bafdca050aaf8) gives \(\sum u_i<3,\ 2/(3n)\le u_i\le6/n\). Its proof also gives that \(B=J-S\) is positive semidefinite, \(\operatorname{tr}B=1,\ \|B\|_{\rm op}\le19/20\), and any two rows of \(S\) have overlap at least \(1/20\). Here \(J\) has entries \(1/n\). With \(u\) reflection-symmetric and \(1/u_i=\sum_j|i-j|u_j\) convex in \(i\), the \(u_i\) increase towards the center from either end. Write \(u_i=m+v_i,\ m=\min u\). The autocorrelation of \(v\) decreases at nonnegative shifts: represent \(v\) by its centered interval superlevels; the intersection size of one interval and a translated second centered interval is nonincreasing in a nonnegative translation. In \(U_d=\sum_{i<n-d}u_i u_{i+d}\) the mixed terms in \(m,v\) also decrease as \(d\) increases. Thus
\[
                 U_d-U_{d+1}\ge m^2\ge4/(9n^2).
\]

For the finite comparison with \(F_d/P_0\) assume \(n\ge28800\). For two-element deleted sets \(R,C\) put \(M_{RC}=\operatorname{per} S_{R^c,C^c}/\operatorname{per}S\). We use the Gaussian omitted-minor estimate proved in effective-band-permanent-cutoff.md (2a301f665300c97ba48b965da658e4cd134ebb66), with the stronger constants available at the natural matrix. In its notation, exchanging one omitted point \(a,b\) gives
\[
 \frac{\|F_R^{\mathrm{Gauss}}-F_C^{\mathrm{Gauss}}\|^2}{\operatorname{per}S}
 \le 2e^3\det(I-B)^{-1}
       (e_a-e_b)^{\mathsf T}B(I-B)^{-1}(e_a-e_b)
 \le \frac{1.52\cdot10^6}{n}.
\]
Indeed \(\det(I-B)^{-1}\le20^{20/19}<25\), the covariance term is at most \(20(2S_{ab})\), and \(S_{ab}\le36/n\). Join arbitrary deleted pairs by at most two exchanges and apply the squared triangle inequality followed by the Gram polarization factor \(1/2\). It follows that \(|M_{RC}-(M_{RR}+M_{CC})/2|\le3.2\cdot10^6/n\).

As in that manuscript, the row-normalized pair kernel \(T_{RC}=\operatorname{per}S[R,C]\) has overlap at least \(1/20^2-36/n\ge1/800\); its unnormalized row sums \(s_R\) lie in \([1-36/n,1]\). For \(y_R=M_{RR}-1\), the two-row expansion yields \((I+T/s)y=v\) with \(\|v\|_\infty\le 2\max(1/s_R-1)+6.4\cdot10^6/n<6.41\cdot10^6/n\). Oscillation and a stationary mean bound the inverse in infinity norm by \(1601\). Hence for every \(R,C\)
\[
                  |M_{RC}-1|\le H/n,\qquad H=1.1\cdot10^{10}.
\]
For single-deletion minors write \(Q_{ij}=\operatorname{per}S_{\widehat i,\widehat j}/\operatorname{per}S\). Row expansion at any remaining row gives \(|Q_{ij}-1|\le(H+36)/n\). Also \(|u_{j+1}-u_j|\le u_j u_{j+1}\sum_i u_i\le108/n^2\), giving uniform entrywise adjacent scaled-column differences at most \(684/n^2\), and absolute column-sum differences at most \(684/n\) (sum of absolute entry changes). Comparing included columns in the two single-deletion minors gives
\[
 |Q_{ij}-Q_{i,j+1}|
  = \left|\sum_{k\ne i}(S_{k,j+1}-S_{kj})M_{\{i,k\},\{j,j+1\}}\right|
  \le 684(1+H)/n^2
\]
by the column-sum cancellation of the constant-one part.

The unscaled cofactor error \(r_{ij}=C_{ij}/P_0-u_i u_j=u_i u_j(Q_{ij}-1)\) has absolute value at most \(36(H+36)/n^3\). Its adjacent-column difference has absolute value at most
\[
        [648(H+36)+36\cdot684(1+H)]/n^4.
\]
Compare common starts and the one endpoint in the sum over a band. Together the last two bounds show that \(|(F_d-F_{d+1})/P_0-(U_d-U_{d+1})|<3\cdot10^{14}/n^3\), proving the claim for the cofactor signs.

For the actual swap use the finite interpolation remainder in linear-convex-band-hull.md (e7dfe95608e2442194f65e8e1312f9054b661737), with gap \(g=1\). It gives \(|(\operatorname{per}A-P_0)/P_0-2(F_d-F_{d+1})/P_0|\le(1024/n)(e^{300000/n^2}-1)<6.15\cdot10^8/n^3\) on the stated range. The preceding lower bound at \(n\ge10^{15}\) is more than sufficient for strict positivity.
