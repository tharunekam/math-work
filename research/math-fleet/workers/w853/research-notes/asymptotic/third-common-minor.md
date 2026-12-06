# A third omitted minor for the distance-band permanent

For the interpolation from the natural distance matrix to an arbitrary permutation of its off-diagonal bands, the displacement estimate
\[
 \log (\operatorname{per} A/\operatorname{per} D)\ \ge\ L/(256n^2)
\]
holds for every integer \(n\ge 4\,000\,000\,000\), in particular for \(n\ge2^{32}\). This note supplies a finite extension of the capacity, natural-permanent and minor-recursion arguments in W853 commit f7b33b7b. It uses a third common-child expansion and spatial summation by parts. All decimal inequalities below are rounded outward.

Write \(A(t)_{ij}=|i-j|+t\delta_{|i-j|}\), \(0\le t\le1\), where \(d+\delta_d\) permutes \(1,\ldots,n-1\), and \(\delta_0=0\). Put \(L=\sum\delta_d^2,\ \tau=\sqrt{L/n},\ z=\sqrt L/n,\ U=\operatorname{diag}(u),\ S=UA(t)U\), with \(S\) doubly stochastic. The established capacity bound is \(3L/(64n^2)\). The natural permanent bound below 3.6 times van der Waerden covers \(L\ge30n^2\), since \(\log 3.6<330/256\). Its two error terms are \(24n e^{-n/81920}\) and \(24e^{-n(3/4096)^2/2}\), already totaling less than .1 at the present threshold and decreasing. In what follows \(z<\sqrt {30}\).

**Scales and omitted minors.** Use \(m=2.75,\ l=.7\). Continue from \(t=0\) while \(\max_i|\log(u_i/u_i(0))|\le.025\). The natural bounds \(3/(4n)<u_i(0)<8/(3n)\) give \(l/n<u_i<m/n\). Each raw perturbation row has sum of absolute values at most \(\sqrt{2nL}=\sqrt2 n\tau\). The natural row overlap is at least .0703; indeed the natural minimum scale exceeds \(3/(4n)\), and the sum of the distances on \(\{0,\ldots,n-1\}\) to the nearer of two sites is at least \((n^2-4)/8\) by splitting at their midpoint and minimizing each subsum at its median. The scaled overlap is at least \(e^{-.05}\cdot.0703-2\sqrt2 m^2\sqrt{30/n}>1/16\). The usual centered inverse bound for \(I+S\) is at most 33. In the normalized perturbation row sum \(u_i\sum_d\delta_d c_{id}\), where \(0\le c_{id}\le 2m/n\), subtract \(m/n\) from every \(c_{id}\) since \(\sum_d\delta_d=0\). Consequently \(\|(\log u)'\|_\infty\le33m^2\tau/n<.022<.025\), which continues these bounds through \(t=1\).

Let \(M_{R,C}=\operatorname{per}(S_{R^c,C^c})/\operatorname{per}S\). The common-child ratio recursion of f7b33b7b applies with maximum entry \(8/n\), overlap \(1/16\), minimum off-diagonal \(.49/n^2\). Write \(\Gamma_r\) for the largest ratio when one of the two omitted sets of size \(r\) exchanges one element. Up to \(R=\lfloor\sqrt n\rfloor\), \(8r/n<1/528\); the contraction is at most \(16/17\) and the additive error at most \(9r/n\). The terminal contribution for \(r\le3\) is at most \((16/17)^{R-3}2(8n/.49)^2<1/n\). Thus \(\Gamma_r-1\le[9(17r+272)+1]/n\). For fixed rows, the sum of the products from \(r\) independent row draws having distinct columns lies in \([1-8\binom r2/n,1]\). Its cofactor-weighted value is one by Laplace expansion, and the ratios between its cofactors are at most \(\Gamma_r^r\). This gives
\[
 |M_1-1|\le2602/n,\qquad |M_2-1|\le5520/n,\qquad |M_3-1|\le8800/n .
\]
For the third bound use \((1+2908/n)^3/(1-24/n)<1+8800/n\).

**Spatial estimates.** Write \(b_k=\delta_{|k|}\), zero beyond the finite support where necessary. In the adjacent difference of \(g_j=1/u_j=\sum A_{kj}u_k\), the distance term costs \(\sum u_k\le m\). Shift the perturbed weight in the summation variable:
\[
 \sum_{k=0}^{n-1}(b_{k-j-1}-b_{k-j})a_k
 = b_{-j-1}a_0-b_{n-1-j}a_{n-1}
 +\sum_{k=0}^{n-2} b_{k-j}(a_{k+1}-a_k).
\]
Here \(|b_k|\le n\), and the interior sum of \(|b_{k-j}|\) is at most \(\sqrt2 n\tau\). Taking \(a_k=u_k\) proves
\[
 n^2\|\Delta u\|_\infty\le m^2(3m)/(1-\sqrt2 m^2\tau/n)<64.
\]
Separating the change of exterior scale, the distance weight, and the raw perturbation gives an adjacent scaled column (or row) difference of 1-norm at most \((102+22t\tau)/n\): the three contributions are \(64/(ln),\,m^2/n,\,2\sqrt2m^2t\tau/n\).

**Common children and the sign of the correction.** Write \(Q_{ij}=M_{\{i\},\{j\}}\), \(C=\{j,j+1\}\), and for \(k\ne i\) set \(v_k=M_{\{i,k\},C}-1\), \(H_k=v_k-S_{kj}-S_{k,j+1}\). Every occurrence of \(M\) is normalized by the same full permanent. For successive \(k,k+1\ne i\), expand in the differing retained row. The common third minors are summed against \(S_{k+1,d}-S_{k,d}\) over \(d\notin C\). Their constant part equals the difference of the two omitted row sums on \(C\), with the sign subtracted in \(H_k\). Therefore
\[
 |H_k|\le5536/n,\qquad |H_{k+1}-H_k|\le8800(102+22t\tau)/n^2.
\]
Set \(a_i=0,\ a_k=u_kH_k\) otherwise. Then \(|a_k|\le15224/n^2\), and when neither index is \(i\),
\[
 |a_{k+1}-a_k|\le(3\,000\,000+540\,000t\tau)/n^3 .
\]
This follows from \(64\cdot5536+2.75\cdot8800\cdot102<3\,000\,000\) and \(2.75\cdot8800\cdot22<540\,000\).

The column common-child identity is
\[
 (Q_{ij}-S_{ij})-(Q_{i,j+1}-S_{i,j+1})
 =\sum_{k\ne i}(S_{k,j+1}-S_{kj})v_k .
\]
The part of the sum containing \(S_{kj}+S_{k,j+1}\) is \(t_{j+1}-t_j-(S_{i,j+1}^2-S_{ij}^2)\), with \(t_j=\sum_kS_{kj}^2\). Hence the difference in \(j\) of \(Z_{ij}=Q_{ij}-1-S_{ij}+t_j-S_{ij}^2\) equals, up to orientation, the common sum with \(H_k\) replacing \(v_k\).

We bound this sum explicitly in units of \(n^{-2}\). The change of exterior scale costs \(64\cdot5536/l\), using \(\sum u_kA_{kj}=1/u_j\); the distance variation costs \(m\cdot15224\). The perturbation uses the spatial identity above with the new \(a\). Two boundary contributions and the two differences next to the omitted row cost at most \(4m\cdot15224t\). The ordinary interior costs
\[
 m\sqrt2\,t\left(3\,000\,000\,\tau/n+540\,000t\,\tau^2/n\right).
\]
At the stated threshold this proves \(n^2|\Delta_j Z|\le549000+169000t+63010000t^2\). Also \(n^2|\Delta t_j|<8600\): write \(t_j=u_j^2\sum_k u_k^2 A_{kj}^2\). The exterior scale costs at most \(2m\cdot64\cdot8/l^2\), since \(t_j\le 8/n\). Shift the entire squared distance-band weight onto the \(u_k^2\); using \(A_{kj}\le n\), the boundary and interior contributions cost \(2m^4+2m^3\cdot64\). Their total is less than 8600.

Let \(T_{ij}=Q_{ij}-1-S_{ij}-S_{ij}^2=Z_{ij}-t_j\), so \(|T_{ij}|\le2611/n\). For \(r_{ij}=u_i u_jT_{ij}\), \(|r_{ij}|\le19800/n^3\), and the integrated uniform adjacent difference satisfies
\[
 n^4\int_0^1\max_{i,j}|\Delta_j r_{ij}|\,dt
 \le m\cdot64\cdot2611
   +m^2(549000+8600+169000/2+63010000/3)
 <165\,000\,000 .
\]

**Band derivative.** The correction to the capacity derivative is \(\sum_d\delta_d q_d\), with \(q_d=2\sum_{i=0}^{n-d-1}u_i u_{i+d}(Q_{i,i+d}-1)\). Its three parts are the sum of \(2r\), \(2A(t)_d W_d\), and \(2A(t)_d^2 U_d\), where \(W_d=\sum (u_i u_{i+d})^2,\ U_d=\sum(u_i u_{i+d})^3\). The differentiated weights obey
\[
 |\Delta(dW_d)|<2800/n^3,\qquad |\Delta(d^2 U_d)|<32500/n^4.
\]
Indeed the sums \(W_d,U_d\) are at most \(m^4/n^3,m^6/n^5\), their differences at most \((m^4+2m^3\cdot64)/n^4,(m^6+3m^5\cdot64)/n^6\). One term disappears at the right end in each of these differences. The perturbative pieces in the recovered bands have nonnegative sign, since \(\delta_d A(t)_d=\delta_d d+t\delta_d^2\), and \(\delta_d A(t)_d^2=\delta_d d^2+t\delta_d^2(2d+t\delta_d)\) with \(2d+t\delta_d>0\).

The nonnegative prefix sums of \(\delta\) have total \(L/2\), by permutation of the distances: \(\sum d\delta_d=-L/2\). Summation by parts therefore bounds the integrated adverse contribution relative to \(L/n^2\) by
\[
 (165000000+19800+2800)/n+32500/n^2<11/256.
\]
Here the term \(19800\) accounts for the single lost endpoint in the residual band. The leading factor two in every band cancels the half in the prefix-sum identity. Subtracting this adverse contribution from the capacity gain completes the claimed range.

Independent third-minor estimate, 6 December 2026.