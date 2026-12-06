# Unrestricted path-band permutations in orders 315 through 349

Let \(D_{ij}=|i-j|\), \(A_{ij}=f(|i-j|)\) with \(f(0)=0\) and all positive distance labels permuted. Write \(\delta_d=f(d)-d,\ L=\sum_d\delta_d^2,\ q=L/n^2\). For every \(315\le n\le349\),
\[
 \log(\operatorname{per}A/\operatorname{per}D)\ge q/256 .
\]
The following two estimates improve the medium range. The small range uses natural-omitted-wick.md and the path variation proof in cutoff-350.md.

## Reflection sectors of the Fourier covariance bound

Let \(R\) reflect the path about its midpoint and \(P_\pm=(I\pm R)/2\). All matrices in the medium covariance construction commute with reflection: the path matrices are symmetric Toeplitz before scaling, the scaling ratios are reflection-invariant by uniqueness, the uniform centering projection commutes with reflection, and the spectral absolute value of the even displacement circulant preserves reflection after restriction to the path. Its positive covariance summands therefore preserve the two orthogonal reflection sectors. The operator norm of a positive sum is the larger of its two compressed norms.

Let \(z_i^\pm=(P_\pm B_0)^{1/2} e_i\) and take the definition \(J\) from cutoff-350.md with these features in place of \(z_i=B_0^{1/2}e_i\). The finite autocorrelation for \(J_-(a)\) is
\[
 c_d^-=\frac1{2n^2}\sum_{i+d<n}a_i^2a_{i+d}^2 (|n-1-2i-d|-d),\qquad c_d^+=c_d-c_d^-.
\]
This follows by taking the difference of \(B_{0,i,i+d}\) and \(B_{0,i,n-1-i-d}\), using symmetric \(a\). The sector Fourier checker bounds signed summands by interval arithmetic before using either autocorrelation to bound the respective nonnegative Fourier powers. Direct finite enclosures give \(J_-(a)\le.08085,\ J_+(a)\le.07620,\ J(a)\le.15467\). For \(e_i=w_i-a_i\), the previous bound on \(J(e)\) also bounds each sector error because orthogonal projections decrease the norm at each Fourier frequency.

Use the notation \(X=PVB_0VP,\ Z=PUTUP,\ Y=Pvv^T P/n\) of the earlier signed covariance bound. Here \(P=I-J\), \(w_i=a_iv_i^2,\ b_i=a_iv_i\); \(v_i,b_i\) are symmetric. The odd Gram features of \(n^2 U X U\) are exactly \(w_i z_i^-\), since \(\sum_i v_i z_i^-=0\); \(Y\) vanishes on the odd sector as well. In the even sector retain the correction \(-b_i\bar z_v^+\) from perturbed-fourier-chains.md. Its squared norm uses the even natural spectral constant. The finite odd Rayleigh lower bound \(754/1546\) and \(\operatorname{tr}B_0^2\le.31091\) imply \(\|B_0|_+\|\le.272\); the bound .506 applies on the odd sector. Estimating the positive part of the diagonal update \(V^2-I\) through its trace yields \(\|X|_\pm\|\le\min(\lambda_\pm v_+^2,\lambda_\pm+s_u^+q/n)\) exactly as for the full covariance, since every diagonal entry of \(P_\pm B_0\) is at most \(1/n\).

For each sector use the positive two-block Gram bound \([x+z+\sqrt{(x-z)^2+4m}]/2\) for \(\|X+Z\|\), where \(x,z\) bound its two summand norms and \(m\) bounds their trace inner product in that sector. The squared Fourier seminorm bound for the odd part is \((\sqrt{J_-(a)}+\sqrt{J(e)})^2\), and for the even part the square includes the additional term \(\sqrt{\lambda_+\gamma I_b}\) from the existing centering correction. Multiply by \(q\) to get \(m\). Add \(\gamma\) only on the even sector for \(Y\). The checker takes the better of this combined spectral bound and the previous full calculation. Its Frobenius and trace bounds still use the full covariance.

## The actual squared row via a displacement summation by parts

Use \(s_0=1.724\) with \(n(S_0)_{ij}\le s_0\), and \(r_0=.391\) with \(n\sum_j B_{0,ij}^2\le r_0\). Write \(y_j=n(S_0)_{ij}\) for a fixed row, so \(\overline y=1,\ \overline{y^2}\le1+r_0\), and \(d_j=v_j-1\). The unperturbed-distance row after changing scales satisfies
\[
 \overline{(1-v_iv_jy_j)^2}
 \le r_0+2(v_+-1)r_0+
      2v_+s_0(s_0-1)A_vq/n+
      (1+r_0)\max(1-v_-^2,v_+^2-1)^2.
\]
To see this, use \(v_iv_j-1=d_i+v_id_j\) in the cross term. The constant part is exactly \(2d_i\overline{(1-y)^2}\). For the other part use \(\overline{|d_j|}\le A_vq/n\) and \(\max_{[0,s_0]}|y(1-y)|=s_0(s_0-1)\). The final term bounds the square.

For the displacement add the exact linear correction \(-2n^{-2}\sum_d \delta_d W_d\), where \(W_d=\sum_{|i-j|=d}b_i b_j(1-b_i b_jd/n)\). Its quadratic correction is at most \(2M^4q/n\) using \(b_i\le M\). Put \(p_d=\sum_{k\le d}\delta_k\ge0\). The linear correction equals \(2n^{-2}\sum p_d(W_{d+1}-W_d)\). For each surviving side, its increment equals
\[
 b_i\Delta b_j[1-(d/n)b_i(b_j+b_{j'})]-(b_i b_{j'})^2/n
 \le (M G/n)\max(1,2K-1),
\]
where \(j'\) is one step farther from \(i\), \(G\ge n\max|\Delta b|\), and \(K=s_0v_+^2\) bounds both \(b_i b_j d/n\) and \(b_i b_{j'}d/n\). There are at most two surviving sides per \(d\). On leaving a side the positive increment is at most \(M e'(K-1)_+\) for the endpoint cap \(e'\). There are at most two such jumps in the whole row. Since \(\sum p_d=L/2\) and \(\max p_d\le.656 L^{2/3}\), the extra linear correction is at most
\[
 2MG\max(1,2K-1)q/n + 4M e'(K-1)_+(.656)(q/n)^{2/3}.
\]
Use the better of this squared-row bound and the former triangle estimate in the actual entry/chain moment comparison. This change does not apply to uncentered Fourier majorant rows.

## Complete coverage

The finite calibration directly bounds every true natural second trace between .31087 and .31091 and every fourth trace between .06519 and .06523 throughout 315–349. The natural stochastic permanent lower is 1.1807768 and the true natural entry cap is 1.724. With these inputs, the finite omitted-coordinate bound gives \(n|Q-1|\le6.693\), \(n|M_2-1|\le20.575\), and \(n\) times the whole half-range of the second omitted row at most 7.841. The half-range already includes the incident entries, so it enters the \(D_2\) derivative term directly.

The 294 small cells cover [.000010,.018] with least slack .0827128. The 142 medium cells cover [.018,.149], giving least adjusted lower 1.198297 versus natural normalized upper 1.197070398. The mixed endpoint capacity ladder covers all \(q\ge.149\) through .150, .155, .190, .205, .265 and .470. Nonidentity implies \(q\ge2/349^2>.000010\); the identity gives equality. All finite paired lower factors use 349. Run `node cutoff-315.js natural-profile/profile.json` beside the earlier asymptotic files.

This proof covers 35 more dimensions. With cutoff-350.md and its predecessors the unresolved unrestricted finite interval is 21–314.
