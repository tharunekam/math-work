# Bounding omitted permanent minors by centered Gaussian products

Let \(S\) be a real symmetric doubly stochastic matrix with nonnegative entries, \(J_{ij}=1/n\), \(B=J-S\), \(G=|B|\), \(\beta_i=G_{ii}\), and \(P=\operatorname{per} S\). Suppose
\[
 n\ge2^{90},\quad \|G\|_{\rm op}\le39/40,\quad {\rm tr}\,G\le58,\quad
 {\rm tr}(G^2)\le1.01,\quad \max_i\beta_i\le3/\sqrt n.
\]
For deletion sets \(R,C\) of the same size \(r=1,2\), set \(M_{RC}=\operatorname{per}S_{R^c,C^c}/P\). Then
\[
   |M_{RC}-(M_{RR}+M_{CC})/2|
          \le 2^{11}\sum_{i\in R\triangle C}\beta_i.                    \tag{1}
\]
No definiteness assumption on \(B\) is needed.

Use the signed Gaussian Wick representation from effective-band-permanent-cutoff.md. Its real selfadjoint isometry and polarization bound the left side by \(\|F_R-F_C\|^2/(2P)\). For a single exchange \(a,b\), the numerator of this bound is
\[
  \mathbb E\left[ |Z_a-Z_b|^2
        \prod_{i\notin H}|g/\sqrt n+Z_i|^2\right],
\]
where \(H=R\cup C\) has \(m=r+1\le3\) sites, \(k=n-m\), \(g\) is a standard circular Gaussian and \(Z\) is independent with real covariance \(G\). Since \(B\mathbf1=0\), \(\sum_i Z_i=0\) almost surely. Let \(V=\mathbb E|Z_a-Z_b|^2\le2(\beta_a+\beta_b)\). The gamma normalization below is \(k!/n^k\), whose ratio to \(P\ge n!/n^n\) is \(\prod_{j=0}^{m-1}n/(n-j)\le2\).

After extracting this normalization and integrating out the phase, write \(s\sim\Gamma(k+1,1)\), \(c=\sqrt{n/s}\), \(T=\|Z\|^2\), \(\eta=1/2048\). On \(s\ge(1-1/1024)n,\ \max|Z_i|\le\eta\),
\[
 \prod_{i\notin H}|1+cZ_i|^2
   \le 1.01\exp[-c^2\Re\sum_i Z_i^2+\eta T].
\]
Indeed the complete linear term vanishes. Omitting at most three sites costs \(6c\eta+3c^2\eta^2<\log(1.01)\) from the linear and quadratic terms. The higher log-series terms contribute at most \(2c^3\eta T/[3(1-c\eta)]<\eta T\).

In a real eigenbasis of \(G\), that quadratic tilt contributes the determinant \(\prod_\lambda(1-\theta_\lambda)^{-1/2}\) with \(\theta_\lambda=2\eta\lambda+(c^4-\eta^2)\lambda^2\). If \(\theta_\lambda\) is negative the contribution is at most one. Its positive part is bounded by \(2\eta\lambda+(1024/1023)^2\lambda^2\), at most \(0.96\) individually and less than \(1.07\) in sum. By convexity \(-\log(1-x)\le 3.36x\) on \([0,0.96]\); thus the determinant is below 7. Under the normalized tilt the squared absolute moment of the real linear functional \(Z_a-Z_b\) is at most \(43V\): each independent real/imaginary covariance in the eigenbasis inflates by at most \(1/[1-(1024/1023+\eta)39/40]<43\). Hence the good contribution to the normalized expectation is at most \(1.01\cdot7\cdot43 V<305V\).

For the complementary region revert to the unnormalized radial integral. The omitted product is bounded by \(((s+T)/k)^k\), since the sum of all \(n\) squared coordinates is \(s+T\) by centering, and all are nonnegative. Change variable \(s'=s+T\), insert the \(\Gamma(k+1,1)\) density, and divide by \(k!/n^k\). The additional multiplier is \((n/k)^ke^T\le e^3 e^T\). The normalization of the Gaussian tilt \(e^T\) is at most \(\exp(58+4.04)<2^{90}\), since \(-\log(1-x)\le x+4x^2\) for \(0\le x\le39/40\). Its covariance is \(G(I-G)^{-1}\preceq40G\). The bad-maximum probability is at most \(p=n\exp[-\sqrt n/(120\cdot2048^2)]\). By Cauchy and the exact fourth moment of a centered circular Gaussian, its contribution is at most \(e^3 2^{90}40\sqrt2 V\sqrt p\). For a good maximum \(T\le n/2048^2\); a bad radius then implies \(s'<(1-1/2048)k\), since \(k\ge n-3\). The gamma lower-tail estimate bounds its contribution by \(e^3 2^{90}40V\exp[-k/(2\cdot2048^2)]\). These two quantities sum to less than \(V\) at \(n\ge2^{90}\); for the maximum estimate \(\sqrt n/(120\cdot2048^2)>69000\) already at the lower endpoint and \(n\exp(-c\sqrt n)\) is decreasing there. This handles the marked factor even when \(V\) is arbitrarily small.

The single-exchange squared norm is therefore at most \(306V(k!/n^k)\le 1224P(\beta_a+\beta_b)\). For arbitrary \(R,C\), exchange their mismatched sites in at most two steps, using \(\|u+v\|^2\le2(\|u\|^2+\|v\|^2)\). Each site of \(R\triangle C\) is used exactly once. Dividing by \(2P\) proves (1), with slack.
