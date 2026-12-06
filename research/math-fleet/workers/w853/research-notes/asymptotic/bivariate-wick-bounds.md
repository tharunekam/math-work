# Bivariate Newton bound for the actual small-displacement remainder

Use \(B_0=J-S_0\succeq0\), \(B(z)=B_0+zG\), and the positive covariance \(C_\Delta\) in convex-cauchy-small.md which dominates both signs of \(G\). Both matrices annihilate the all-ones vector. Let \(X\) be a centered circular complex Gaussian vector of covariance \(B_0\), and let \(Y\) be independent of \(X\), with covariance \(C_\Delta\). Factor \(G=C_\Delta^{1/2}K C_\Delta^{1/2}\) with a real contraction on its support. Use two standard Gaussian copies to realize the \(Y\)-cross-contraction \(K\). For \(z\ge0\) the two mixed variables \(X+\sqrt zY\) on the two sides have cross covariance \(B(z)\); their marginal covariance is \(B_0+zC_\Delta\). Polynomial continuation identifies every coefficient for the signed permanent expansion.

Let \(E_{k,j}=[t^j]e_k(X+tY)\), of bidegree \((k-j,j)\). Distinct bidegrees are orthogonal and remain so when applying \(K\) on all \(Y\)-coordinates. Thus the order-\(z^j\) contribution from signed entry-degree \(k\) is the \(Y\)-cross-contraction of \(E_{k,j}\) with itself, times \((-1)^k A_k,\ A_k=n^k/(n)_k\). Use Hilbert tensor norms on holomorphic polynomials divided by \(\sqrt{(k-j)!\,j!}\). Multiplication followed by symmetrization in each species is contractive.

In the Newton expansion of \(e_k\), separate \(P_{k,j}\), the contributions using only quadratic power sums, from \(D_{k,j}\), all other contributions. The polynomial of pure paired contractions is precisely the contribution with \(P\) on both sides; this is the convex part already retained in the Cauchy proof. The nonpaired coefficient in absolute value is bounded by
\[
 A_k (k-j)!\,j!\,[2\,p_{k,j} d_{k,j}+d_{k,j}^2]
\]
when \(p,d\) majorize the two corresponding Hilbert tensor norms. Only \(j\ge2\) matter for the error beyond first order at \(z=1\).

Write \(F\ge\|C_\Delta\|_F\), \(\delta\ge n\max_i(C_\Delta)_{ii}\), \(\sigma\ge\|B_0\|_F^2\). The Hilbert norm of \(\sum_i X_i^{\ell-s}Y_i^s\) squared equals \(\sum_{im}(B_0)_{im}^{\ell-s}(C_\Delta)_{im}^s\). For \(s=0\) use \(n^{-(\ell-2)}\mu_{\ell,\mathrm{upper}}\) from the natural entry validator. For \(s=1\) the bound is \(n^{-(\ell-2)}\sqrt\sigma F\) by Frobenius Cauchy–Schwarz and \(|(B_0)_{im}|\le1/n\). For \(s\ge2\) use \(n^{-(\ell-2)}F^2\delta^{s-2}\), since \(|(C_\Delta)_{im}|\le\delta/n\) by positivity. Multiply square roots by \({\ell\choose s}\), the coefficient of the power-sum expansion, to obtain the nonnegative weights \(w_{\ell s}\).

Start at \(p_{00}=1,d_{00}=0\), using zero for unsupported degrees. The bivariate Newton recursions are
\[
 \begin{split}
 k p_{k,j}&\le\sum_s w_{2s}p_{k-2,j-s},\\
 k d_{k,j}&\le\sum_s w_{2s}d_{k-2,j-s}+
   \sum_{\ell=3}^k\sum_s w_{\ell s}(p_{k-\ell,j-s}+d_{k-\ell,j-s}).
 \end{split}
\]
These inequalities specify upper recurrences by taking equality with the majorants on the right. The linear term is absent because each species has zero coordinate sum. The program maintains the pure and nonpaired upper coefficients separately, rounding each upward to a \(10^{-35}\) grid. It never subtracts independently rounded upper bounds.

For this application let \(D_v=V-I,\ t\ge\|D_v\|,\ \sum_i d_i^2\le D_2,\ \gamma\ge\operatorname{Var}(v)\), \(\lambda_0\ge\|B_0\|\), \(P=I-J\). With the existing notation,
\[
 C_\Delta=P[tB_0+(1+1/t)D_vB_0D_v]P + Pvv^TP/n + PUTU P .
\]
Use \(F=(2t+t^2)\sqrt\sigma+\gamma+z\), \(z=\sqrt{2A_4q/n}\,v_+^2\). The first term's diagonal in units \(1/n\) is at most \(t+(1+1/t)(t+\sqrt{\lambda_0D_2/n})^2\): its Gram features are \(d_i z_i-n^{-1}\sum d_j z_j\), with \(\|z_i\|=1/\sqrt n\). The second term costs at most \((v_+-v_-)^2\). In the third term, before projecting, a single scaled site's feature in the same units has norm at most \(M(2q)^{1/4}\), since the absolute circulant multiplier has constant diagonal at most \(\sqrt{2L}\). The norm of its mean feature in the same units is at most \(\sqrt z\) by the unprojected Frobenius bound for \(UTU\). The triangle inequality after centering thus adds \([M(2q)^{1/4}+\sqrt z]^2\). These estimates use the positive covariance rather than replacing it by the signed increment.

Take the smaller of this genuine Taylor coefficient bound and the independent circle bounds for each \(5\le k\le22\). Degrees three and four use their exact polynomial remainders, and the high-degree tail retains its Cauchy bounds. No extra sign is assumed for the stochastic path.
