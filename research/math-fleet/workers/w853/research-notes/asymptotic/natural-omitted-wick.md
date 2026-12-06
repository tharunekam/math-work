# Natural cofactor ratios from omitted Gaussian coordinates

Let \(S\) be symmetric and doubly stochastic, \(B=J-S\succeq0\), \(B\mathbf1=0\), \(B_{ii}=1/n\), and \(n\max S_{ij}\le s\). Let \(\sigma\ge\operatorname{tr} B^2\), \(H=\operatorname{per}S/(n!/n^n)\). Suppose a lower bound \(H\ge H_*>0\) is available. This note derives quantitative estimates for \(M_{I,J}=\operatorname{per}(S_{-I,-J})/\operatorname{per}S\), for deleted sets of a fixed size \(r=|I|=|J|\). The half-range of the two-deletion minors refers to variation of one deleted row with the other deleted row and both deleted columns fixed.

Take a circular complex Gaussian \(Z\) with covariance \(B\). Write \(e_k\) for the full elementary symmetric polynomial, and \(e_k^I\) for the one with coordinates in \(I\) removed. By comparing powers of the common independent scalar Gaussian in the signed Wick formula,
\[
 H M_{I,J}=\sum_{k=0}^{n-r}(-1)^k A_{k+r}\, \mathbb E(e_k^I\overline{e_k^J}),\quad
 A_d=n^d/(n)_d.
\]
Indeed, before normalizing, the coefficient is \((n-r-k)!n^{-(n-r-k)}\). For \(r=0\) this is the previously established full natural expansion.

Let \(c_0=1\) and \(c_k=k^{-1}\sqrt\sigma\sum_{j=2}^k n^{-(j-2)/2}c_{k-j}\). These are upper bounds on \(\|e_k\|_2/\sqrt{k!}\), since \(p_1=0\) and \(\|p_j\|_2/\sqrt{j!}\le\sqrt\sigma n^{-(j-2)/2}\); here \(p_j=\sum_iZ_i^j\). Multiplication of symmetric tensors contracts their Hilbert norms after dividing the Gaussian polynomial norms by the square roots of the corresponding factorials. Dividing the generating polynomial by \(\prod_{i\in I}(1+Z_i t)\) gives
\[
 \frac{\|e_k^I-e_k\|_2}{\sqrt{k!}}\le
 v_{r,k}=\sum_{\ell=1}^k {r+\ell-1\choose\ell} n^{-\ell/2}c_{k-\ell}.
\]
The binomial coefficient counts all monomials of total degree \(\ell\) in the omitted \(r\) variables. Each variable has variance \(1/n\). Consequently the absolute contribution of the difference of the \(k\)-th terms of \(HM_{I,J}\) and \(H\) is at most
\[
 k!\{(A_{k+r}-A_k)c_k^2+
      A_{k+r}(2 c_kv_{r,k}+v_{r,k}^2)\}.
\]
Because \(c_1=0\), consecutive parities have different sizes. The bounds retain the required factor \(1/n\) in the leading correction.

For sets \(I,I'\) differing only at \(u,u'\), the generating polynomials give exactly
\(e_k^I-e_k^{I'}=(Z_{u'}-Z_u)e_{k-1}^{I\cup I'}\).
The variance of \(Z_{u'}-Z_u\) equals \(2S_{uu'}\le 2s/n\). Thus the order-\(k\ge1\) contribution to the half-range of \(HM_{I,J}\) is at most
\[
 \tfrac12 k! A_{k+r}\sqrt{2s/n}
          (c_k+v_{r,k})(c_{k-1}+v_{r+1,k-1}).
\]

## Uniform tail after deletions

Let \(m=n-r\), \(T=\sum_i|Z_i|^2\), \(b=\sum_{i\in I}Z_i\), and fix \(\alpha=1/2\). Phase-integrate the product of the \(m\) squared linear factors and use arithmetic-geometric mean. Since the remaining coordinates sum to \(-b\), for any \(t\ge0\)
\[
 \sum_k |e_k^I|^2t^k \le
 (1+[tT+2\sqrt t|b|]/m)^m
 \le e^\alpha(1+tT'/m)^m,\qquad T'=T+|b|^2/\alpha .
\]
The second inequality follows from \(2\sqrt t|b|\le\alpha+t|b|^2/\alpha\).
Optimization in \(t\), as in natural-newton-bound.md, gives
\[
 \frac{m^k}{(m)_k}|e_k^I|^2\le e^\alpha e\sqrt{k}\,(T')^k/k!
 \quad(k\ge1).
\]
The nonnegative form for \(T'\) has trace at most \(\tau=1+r^2/(n\alpha)\) and Frobenius norm at most \(L=\sqrt{\sigma}+r^2/(n\alpha)\), since the added rank-one term has trace at most \(r^2/(n\alpha)\). In these parameter ranges \(\tau\ge L\). Comparing the logarithmic moment generating coefficients yields \(\mathbb E (T')^k/k!\le L^k\exp(\tau/L-1)\), exactly as for the natural quadratic form. Cauchy–Schwarz gives the same bound for the cross term from any two size-\(r\) deleted sets. With \(v=(n/m)L\), the sum of all absolute normalized terms of \(HM_{I,J}\) from degree \(d\) onward is at most
\[
 U_r(d)=A_r\,e^{1+\alpha+\tau/L-1}\sqrt d\,v^d/
          [1-v\sqrt{(d+1)/d}].
\]
Use \(U_r+U_0\) for the tail of the minor difference against \(H\); use \(U_r\) for the tail of its half-range. The denominator must be positive, as checked in the code.

The accompanying integer/rational program evaluates these estimates separately at each dimension, rounds all square roots upwards, asserts geometric decay, bounds exponentials by a finite rational series and geometric tail, and rounds the three conclusions up. The reported \(K_1,K_2,R_2\) mean \(n|M_1-1|\le K_1,\ n|M_2-1|\le K_2,\ n\,\operatorname{halfRange}(M_2)\le R_2\). The last quantity already includes all incident terms. For example at 325 through 349, supplying \(\sigma=.31091,\ s=1.724,\ H_*=1.18\), the maxima are 6.648432078, 20.413792232 and 7.754877190. The source accepts other certified input values. Any application must establish its supplied natural statistics.
