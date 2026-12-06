# Centered scale moments and finite natural derivatives

Let \(q=L/n^2\) be the mean-square band displacement used throughout the W853 path permanent comparison. The following independent ranges satisfy \(\log(\mathrm{per}A/\mathrm{per}D)\ge q/256\).

| Order range | Inclusive displacement |
|---|---|
| 400–499 | \(0\le q\le .150\) |
| 425–499 | \(0\le q\le .165\) |
| 450–499 | \(0\le q\le .183\) |

The row-square Fourier and grouped Cauchy machinery is from cutoff-500-fourier.md (2751ea4c37c152a31b15ff9080b273d2f83cf848). Two additional inputs are used here.

## Finite natural derivative calibration

For each of the one hundred orders \(400,\ldots,499\) construct a symmetric integer trial \(w_i\) with unit \(10^9\), as in finite-schatten-medium.md (2481b857bc4ea51289254ab2cbced8adac3e8216). Verify raw row targets to \(10^{-8}\) and hence true scale \(a_i/x_i\in[1/c,c]\), with \(x_i=w_i/10^9,\ c=1.000001\). The six-dimensional prefix Gram verifier of that note then proves \(.31087\le\operatorname{tr}B_0^2\le.31091,\ .06519\le\operatorname{tr}B_0^4\le.06523,\ \|B_0\|_{\rm op}<.506\) throughout these orders. Write \(\widehat S_{ij}=x_i x_j|i-j|/n^2\), \(S_0=\operatorname{diag}(a/n)D\operatorname{diag}(a/n)\), \(\epsilon=c^2-1\); entries differ by at most \(\epsilon\widehat S_{ij}\).

The natural-only cofactor derivative in convex-cauchy-small.md (143e3fd697e7894a501053727399760a1d3f3819) uses the two maxima over common sites \(j=i+d,\ j+1<n\)
\[
 D_1=\max_d n^{-1}\sum_i a_i a_j n^2|\Delta_j S_{0,ij}|,\qquad
 D_2=\max_d n^{-1}\sum_i a_i a_j n\|\Delta_j S_0\|_1 .
\]
The attached program computes the raw analogues exactly by integer sums, first computing every raw column difference once. Each raw gradient term changes by at most \(\epsilon\) times the sum of its two original distance entries. Thus an upper enclosure for \(D_1\) is \(c^2(\widehat D_1+2\epsilon n\,2.56^2\,3.65)\), using \(x_i\le2.56,\ \overline{x^2}\le3.65\). For \(D_2\) use \(c^2(\widehat D_2+2\epsilon n\,3.65(1+10^{-8}))\) by the raw column residual. These raw scale bounds follow from the tighter natural bounds in 973c51c40d9d2465d513dddb3c7d57d5f9275026 and the scale enclosure. The largest resulting upper bounds are 16.456085444 and 10.943735943, so the small-range ledger uses 16.46 and 10.95.

The same program computes the natural centered squared-row quantities \(g_i=n\sum_j(B_0)_{ij}^2\). With \(c_i=(i+1/2)/n-1/2\), symmetry gives \(1+g_i=a_i^2(c_i^2\overline{a^2}+\overline{a^2c^2})\). The trial expression is within a factor \(c^4\) of the true right hand side. All values belong to [.161,.391], and \(\overline{a^4}<16.42\). The accompanying finite profile artifacts at 973c51c40d9d2465d513dddb3c7d57d5f9275026 give \(1.083\le a_i\le2.542,\ a_0\le1.085,\ n|\Delta a_i|\le3.923,\ \mathrm{TV}(a)\le2.917,\ \overline{a^2}\le3.644\). The large-order profile is not needed to sharpen any of these finite constants.

For \(n\ge400\) in the specified range the committed finite-natural-minors.js/.json at the same revision give natural \(K_1\le13.057,\ K_2\le34.141,\ h_2\le10.341,\ s\le1.724\). The 256-cell grid of interpolation-shape.js gives raw normalized-by-natural-scale row overlap .367693371 at \((400,.015)\). Apply the grouped Cauchy argument of cutoff-500-fourier.md, now with the directly measured \(D_1,D_2\). The small checker uses degree 26 and radius rounded down from \(.40/\sqrt{q_+}\), in outward cells for \(.000004\le q\le.015\). Nonidentity automatically lies above the lower endpoint, since \(n\le499\).

## A centered bound for scale moments

Let \(S^*=HAH,\ H=\operatorname{diag}(a_i/n)\), \(r_i=\sum_j S^*_{ij}\), \(V=\operatorname{diag}(v_i)\) where \(VS^*V\) is stochastic, and \(d_i=v_i-1,\ t\ge\max|d_i|\). Write \(m=2.542,\ e=1.085,\ W_0=2.917,\ d_R=m(W_0+e)\). As proved in convex-cauchy-small.md, \(\sum|r_i-1|\le d_R q,\ 0\le\sum(r_i-1)\le m^2q,\ \sum|d_i|\le A_v q\). The same multiplier-interpolation formula there with the updated constants supplies \(A_v\). The identity for total stochastic mass gives exactly
\[
 2\sum d_i=-\sum(r_i-1)-2\sum d_i(r_i-1)-d^T S^*d.
\]
Since \(\|S^*\|_{\rm op}\le r_+\) and \(\sum d_i^2\le t A_v q\),
\[
 -s_-q\le\sum d_i\le s_+q,\qquad
 s_+=td_R+r_+tA_v/2,\quad s_-=s_++m^2/2 .
\]
This retains the strongly canceling signed mean instead of replacing it by the total absolute movement.

Put \(\rho_g=.391,\ c_g=.276,\ e_g=.115\) so \(|g_i-c_g|\le e_g\). For a positive diagonal \(W\),
\(\|W B_0 W\|_F^2\le n^{-1}\sum g_i W_{ii}^4\) by termwise arithmetic-geometric mean. Taylor's inequality on \([v_-,v_+]\) gives \(v_i^4\le1+4d_i+6v_+^2d_i^2\), \(v_i^{-4}\le1-4d_i+10v_-^{-6}d_i^2\). Consequently
\[
 \begin{split}
 \|V B_0V\|_F^2&\le \sigma+(q/n)[4(c_gs_++e_g A_v)+6\rho_g v_+^2tA_v],\\
 \|V^{-1} B_0V^{-1}\|_F^2&\le \sigma+(q/n)[4(c_gs_-+e_g A_v)+10\rho_g v_-^{-6}tA_v],
 \end{split}
\]
where \(\sigma=.31091\). Take the smaller of each bound and its old endpoint scaling estimate. The second line improves the earlier Frobenius dual lower to
\[
 \mathrm{tr}B^2\ge
 \frac{[.31087-(m^2+16.42)q/n]^2}{\|V^{-1}B_0V^{-1}\|_{F,\mathrm{cap}}^2},
\]
whose numerator before squaring is positive on all cells.

For \(X=PV B_0VP\), put \(u_i=v_i^2-1\), \(s_u=2s_++tA_v\), \(s_u^+=(s_u+(2+t)A_v)/2\). Then \(\sum u_i\le s_u q,\ \sum_i (u_i)_+\le s_u^+q\), as \(\sum|u_i|\le(2+t)A_vq\). The diagonal of \(B_0\) equals \(1/n\). Hence \(\mathrm{tr}X\le1+s_u q/n\), and
\[
 \|X\|_{\rm op}\le\|B_0^{1/2}V^2 B_0^{1/2}\|_{\rm op}
 \le\lambda+s_u^+q/n
\]
by bounding the positive part of the diagonal update through its trace. Use the smaller of these estimates and their previous \(v_+^2\) bounds. With the new \(X\) Frobenius, spectral and trace bounds, retain the earlier Fourier-trace increment estimate and the exact restricted row-square inequality for the covariance majorant. The nonlinear Schatten, paired-cycle and conditional-Hölder computations are unchanged.

The intermediate checker uses lower raw overlaps .2982, .2970 and .2944 for the orders 400, 425 and 450 respectively. The integer geometry runs on \((400,.150),(425,.165),(450,.185)\) give .298270874, .297054890 and .294491969. The last upper argument exceeds the endpoint needed in its strict certificate. The auxiliary profile interpolation computations printed by the ledger retain their conservative estimates; the tighter squared-row and scale-moment inputs are certified by the dedicated finite programs described above.

Run node finite-spatial-400.js, node grouped-cauchy-400.js, and node centered-scale-medium-450.js profile.json. Their exact output covers the two checks separately, with the small range shared by all three order ranges. This packet includes no search through band permutations.
