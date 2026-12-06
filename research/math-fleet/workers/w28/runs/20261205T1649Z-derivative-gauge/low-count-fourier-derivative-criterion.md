# Removing a smooth marked component from the full differentiation problem

Let \(Y=\sum_p B_p w(p)\), \(w(p)=\log(p/(p-1))\), with independent ordinary marks of probabilities \(1/p\). Write \(\mu\) for its law. Use \(H=1/h\) and fixed \(0<a<b<1/2\). Let \(N_H\) count selected primes in \([H^a,H^b]\), with any fixed consistent endpoint convention.

There exist a fixed integer \(K=K(a,b)\) and \(\epsilon>0\) such that, for the nonnormalized measures
\[
 \nu_H(E)=\Pr(Y\in E,\ N_H\ge K),\qquad \lambda_H=\mu-\nu_H,
\]
uniformly over all real \(y\) and \(-2\le u\le 2\),
\[
 \left|h^{-1}\nu_H[y,y+uh]_{\mathrm{or}}-
   u\,h^{-1}\nu_H[y,y+h]_{\mathrm{or}}\right|\ll H^{-\epsilon}.       \tag{1}
\]
Intervals are oriented: for \(u\ge0\) use \((y,y+uh]\); for \(u<0\) take minus the measure of \((y+uh,y]\). This is unconditional and uniform at moving centres. The high-count component is allowed to have large baseline density; only its variation across the fine window is bounded here. The result equally applies to a prefix containing the band, or after arbitrary further events depending only on the outside bits. It also applies to the union of the high-count sectors in any fixed finite collection of disjoint bands below exponent \(1/2\): partition by the first high band and restrict the other bits independently. Constants can depend on the collection. The logarithmic-coordinate version suffices for the original ratio question at every interior point, because \(x=\exp(-y)\) is a smooth local coordinate with nonzero derivative.

## A Fourier estimate for the whole count sector

Take \(b<\beta<1/2\), \(D=6\), and Fourier convention \(e^{i\tau v}\). Uniformly for \(H^\beta\le|\tau|\le H^D\),
\[
 \left|\sum_{H^a\le p\le H^b}{e^{i\tau w(p)}\over p-1}\right|
 \ll H^{-\gamma}
\]
for some \(\gamma>0\). Apply the elementary Vaughan/derivative-test estimate in prime-reciprocal-exponential-sum.md to each dyad \(Q\) intersecting the band. The normalized frequency \(|\tau|/Q\) lies between \(Q^{c}\) and \(Q^{C}\) for fixed positive \(c,C\), by the strict exponent margins. The dyadic odds masses sum to \(O_{a,b}(1)\); endpoint intervals use the sharp-subinterval version of that estimate. The proof does not require \(b/a\) close to one.

Write \(o_p=1/(p-1)\) and
\[
 P_\tau(z)=\prod_{p\text{ in band}}(1+z o_p e^{i\tau w(p)}).
\]
The \(k\)-th coefficient, multiplied by the band void probability, is exactly the Fourier transform of the part with \(N_H=k\) on these bits. Choose \(0<\eta<\min(\gamma/2,a/3)\). For \(|z|=H^\eta\), the individual factors are in the Taylor region of \(\log(1+w)\). The linear sum in the log is \(O(H^{\eta-\gamma})\); the remaining terms are \(O(H^{2\eta}\sum_{p\ge H^a}o_p^2)=O(H^{2\eta-a})\). Hence \(\sup_{|z|=H^\eta}|P_\tau(z)|\ll1\). Cauchy's coefficient bound, summed geometrically over \(k\ge K\), gives
\[
             |\widehat\nu_H(\tau)|\ll H^{-\eta K}
             \qquad(H^\beta\le|\tau|\le H^D).                          \tag{2}
\]
Here the independent outside subprobability measure contributes a transform of modulus at most one. Formula (2) bounds the actual positive count sector, including all counts above the threshold. Choose fixed \(K\) with \(\eta K>3D+5\). On the complementary low-frequency range the trivial bound one suffices.

## Sharp intervals and a summable error

Take a nonnegative smooth density \(\rho\) compactly supported in \([-1,1]\) and write \(\delta=H^{-3}\). The smoothed high-count density \(g=\nu_H*\rho_\delta\) obeys
\[
             \|g\|_\infty\ll H^\beta,\qquad
             \|g'\|_\infty\ll H^{2\beta}.
\]
Indeed Fourier inversion bounds its derivatives of order \(l=0,1\) by a constant times \(\int |\tau|^l|\widehat\nu_H(\tau)\widehat\rho(\delta\tau)|d\tau\). Below \(H^\beta\) this is \(O(H^{(l+1)\beta})\). In the range up to \(H^D\) use (2). Above \(H^D\) use the trivial bound for \(\widehat\nu_H\) and the rapid decay of \(\widehat\rho\); since \(D=6>3\), a fixed sufficiently large decay order makes this contribution \(O(H^{-2})\).

For any interval \(J\), positivity and the compact support of \(\rho_\delta\) sandwich \(\nu_H(J)\) between the \(g\)-integrals on intervals contracted and expanded by \(\delta\) at both ends. This also treats atoms and tiny intervals. Their differences from \(\int_J g\) are \(O(\delta H^\beta)\). For \(J\subset[y-2h,y+2h]\),
\[
 \int_J g=|J|g(y)+O(h^2H^{2\beta}).
\]
After division by \(h\), both errors are polynomially small since \(2\beta<1\). This proves (1). It is a spatial smoothing statement, independent of any differentiability, coarse density, or rational arithmetic premise.

## An exact criterion at a fixed centre

Use \(h_n=2^{-n}, H_n=2^n\); the low-count measure \(\lambda_n=\lambda_{H_n}\) may change with \(n\). For any measure \(\kappa\) let
\[
 B_n(\kappa,u)=h_n^{-1}\kappa[y,y+u h_n]_{\rm or}.
\]
For the full measure put \(D_n=B_n(\mu,1)\). Define
\[
 b_n=B_n(\lambda_n,1)-\tfrac12 B_n(\lambda_n,2),\qquad
 d_n=\sup_{1/2\le |u|\le1}
       |B_n(\lambda_n,u)-u B_n(\lambda_n,1)|.
\]
Then the ordinary two-sided derivative of the CDF of \(\mu\) at \(y\) exists as a finite real number if and only if
\[
          \sum_{n\ge1} b_n\text{ converges in }\mathbb R,\qquad
          d_n\longrightarrow0.                                        \tag{3}
\]
If so its value is \(\lim_n D_n\); its positivity must additionally be checked.

Indeed \(D_n-D_{n-1}=b_n+O(2^{-\epsilon n})\) by (1), testing \(u=2\) at scale \(n\). The cumulative error converges absolutely. The full oscillation on \(1/2\le|u|\le1\) differs from \(d_n\) by \(O(2^{-\epsilon n})\). Every sufficiently small nonzero displacement is of the form \(u h_n\) with \(1/2\le |u|\le1\). These observations prove both implications, including the signed left side. The same criterion uses the simultaneous low-count event for any of the finite band collections above. Simple equality of adjacent densities in the limit would miss potentially nonsummable drift between dyadic scales, which is why the first condition is a signed series.

In particular, at any supporting point at which previous W28 results give a strictly positive lower density on both sides, verifying (3) would give a genuine positive derivative. Conversely a failure of (3) at a given point excludes a finite derivative there. This identifies the entire part of the problem that can still carry fine-scale shape oscillation and accumulated dyadic drift. It does not assert either behaviour for the actual low-count remainder.
