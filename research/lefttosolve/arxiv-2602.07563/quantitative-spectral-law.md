# A uniform rate for the full reciprocal-zero distribution

Put \(N=k(k-1)/2,\ p=k/m,\ q=k/n\) for arbitrary \(m,n\ge k\ge2\). Let \(\mu\) put mass \(1/N\) on each reciprocal numerator zero \(\lambda\) of the compressed recurrence, including zero eigenvalues and counting multiplicities. Let \(\nu_{p,q}\) be the law of
\[
 A(X,Y)=\frac{X-Y}{(1-pY)(1-q+qX)}
\]
for density two on the triangle \(0<Y<X<1\). Give \(\mathbb C\) the bounded distance \(d(z,z')=\min(1,|z-z'|)\). Then with an absolute constant,
\[
                  W_{1,d}(\mu,\nu_{p,q})\le C\,\frac{\log^2(2k)}k.
\]
The parameters of the comparison law are those of the actual board. Both dimensions may vary arbitrarily. On the natural projections to the unit circle or to \([0,1]\) the corresponding estimate is ordinary Wasserstein distance. The bounded distance on \(\mathbb C\) allows exceptional eigenvalues far from the real interval. Controlling the spectral radius at every rank remains open.

## Reciprocal pairs and the logarithmic potential

Use the [all-size quotient and slit-plane transform](limiting-spectral-law.md). Set \(M=N+k\). The matching transform is \(F=P/D\), with \(P(u)=\prod_{j=1}^N(1-\lambda_j u)\) and \(D(u)=\prod_{j=1}^M(1-\alpha_j u)\), \(0\le\alpha_j\le1\). The substitution \(u(w)=4w/(1+w)^2\) gives the quadratic
\[
 Q_a(w)=(1+w)^2-4aw=w^2+2(1-2a)w+1.
\]
For each \(\lambda_j\), take the angles of both reciprocal roots of \(Q_{\lambda_j}\), including repeated roots, to form an angular probability measure \(\rho\) on \(2N\) points. The corresponding \(2M\) angles for the pivots give \(\pi\); these roots are all unimodular. Add \(2k\) roots at \(-1\) to the numerator side, giving \(\rho_*=(N\rho+k\delta_{\pi_{\rm angle}})/M\), with \(\pi_{\rm angle}=\pi\) radians. Now the lifted rational transform \(G(w)=F(u(w))\) is exactly a ratio of the two monic polynomials with these two equally long root lists. Common factors may be retained on both sides.

Set \(r=e^{-1/k}\) and \(h(\theta)=\log|G(re^{i\theta})|\). All circle integrals below use normalized angular measure. Possible numerator zeros on this circle give integrable logarithmic singularities. The holding-path estimate from the slit-plane proof gives
\[
 h^+\le 2(2k-1)\log[(1+r)/(1-r)],\qquad \int h\ge0.
\]
The second inequality is Jensen at \(G(0)=1\). Thus \(\|h\|_1\le C k\log(2k)\). Also, writing \(g_j=|\log|z||\) for either member \(z\) of the reciprocal pair of \(\lambda_j\), Jensen yields
\[
 \sum_j (g_j-1/k)_+\le Ck\log(2k),\qquad \sum_j g_j\le Ck\log(2k).
\]
Only the smaller root in an off-circle pair enters the Jensen sum. A unit-circle pair contributes zero. This gives the second inequality after adding \(N/k\).

## Smoothing the root angles

For each root \(z=|z|e^{i\phi}\) in either list replace its unit angular atom by the Poisson measure with center \(\phi\) and Fourier multipliers \(e^{-|j|s}\), where \(s=|\log(r/|z|)|\). At \(s=0\) keep the atom. Denote the resulting measures by \(\widetilde\rho_*,\widetilde\pi\). With the convention \(\widehat f(j)=\int e^{-ij\theta} f(\theta)d\theta/(2\pi)\), the elementary expansion of \(\log|re^{i\theta}-z|\) has nonconstant Fourier coefficient \(-e^{-|j|s}e^{-ij\phi}/(2|j|)\). At a root on the circle the same formula follows by radial approximation in \(L^1\), or from the Fourier series of \(\log|2\sin(\theta/2)|\). Summing \(2M\) terms on each side gives the exact identities
\[
    \widehat{\widetilde\rho_*-\widetilde\pi}(j)
       =-\frac{|j|}{M}\widehat h(j)\quad (j\ne0).
\]

Use geodesic distance on the angle circle. A Poisson measure of parameter \(e^{-s}\) lies within mean distance at most \(C\psi(s)\) of its central atom, where \(\psi(0)=0,\ \psi(s)=s\log(e/s)\) for \(0<s<1\), and \(\psi(s)=1\) for \(s\ge1\). For \(s\le1\) the Poisson density is bounded by \(Cs/(s^2+\theta^2)\) on \([-\pi,\pi]\); integrate against \(|\theta|\). For larger \(s\) use distance at most \(\pi\). Since \(\psi\) is concave, the average de-smoothing cost is bounded by \(C\psi(\bar s)\). The numerator has \(\bar s\le 1/k+\sum_j g_j/M=O(\log(2k)/k)\), and all denominator values are \(s=1/k\). Therefore the sum of the two costs is at most \(C\log^2(2k)/k\).

It remains to compare the smoothed measures. For a real 1-Lipschitz test \(f\), convolve with a common Poisson kernel at radius \(e^{-\delta}\), writing \(f_\delta\), with \(\delta=1/k\). The uniform approximation error is at most \(C\psi(\delta)\). Let \(|D|\) denote the Fourier multiplier \(|j|\). The preceding Fourier identity yields
\[
 \left|\int f_\delta\,d(\widetilde\rho_*-\widetilde\pi)\right|
       \le M^{-1}\|h\|_1\;\||D|f_\delta\|_\infty .
\]
All Fourier series in this test converge absolutely. Since \(f\) is absolutely continuous and \(|f'|\le1\) almost everywhere, \(|D|f_\delta\) is the convolution of \(f'\) with the conjugate Poisson kernel
\[
 \frac{2e^{-\delta}\sin\theta}{1-2e^{-\delta}\cos\theta+e^{-2\delta}} .
\]
Its \(L^1\) norm is \(O(\log(e/\delta))\), since its modulus is bounded by \(C|\theta|/(\delta^2+\theta^2)\) for \(0<\delta\le1\). Thus the last pairing is \(O(\log^2(2k)/k)\). Removing the extra fraction \(k/M\) of atoms at angle \(\pi\) costs at most \(\pi k/M\). The Lipschitz dual characterization of \(W_1\) now gives
\[
                     W_1(\rho,\pi)\le C\log^2(2k)/k.
\]

## Returning to the true eigenvalues and the continuum grid

The angular map \(b(\theta)=(1+\cos\theta)/2\) is \(1/2\)-Lipschitz. For a pivot its two angles have the same image, exactly \(\alpha_j\). For a numerator pair the images are also equal. The true eigenvalue is \(\lambda_j=1/2+(z+1/z)/4\). When \(g_j\le1\), \(|\lambda_j-b(\arg z)|\le Cg_j\), by the exponential expansion of \(z\) and \(1/z\); for \(g_j>1\) the bounded cost is at most one. The empirical coupling therefore costs \(O(\log(2k)/k)\). Combined with the angular estimate this gives the asserted rate against the actual finite pivot distribution.

Finally its \(M\) points have values \(A(i/k,(j-1)/k)\) for \(1\le j\le i\le k\). The function \(A\) takes values in \([0,1]\), increases with \(x\), and decreases with \(y\). These properties follow directly from its formula; for example the derivative in \(x\) has the sign of \(1-q+qy\), and the derivative in \(y\) has the sign of \(px-1\). Give corner singularities on the diagonal the value zero, retaining these monotonicities on the ordered triangle. Round \(X=\max(U,V), Y=\min(U,V)\) for independent uniform \(U,V\) to the indicated upper-left cell corner. Off-diagonal cells have mass \(2/k^2\) each and diagonal cells together have mass \(1/k\). For \(j<i\) each cell oscillation is at most
\[
 [A(i/k,(j-1)/k)-A((i-1)/k,(j-1)/k)]
 +[A((i-1)/k,(j-1)/k)-A((i-1)/k,j/k)].
\]
The first differences telescope in \(i\) at fixed \(j\), and the second telescope in \(j\) at fixed \(i\). Each sum is at most one. Thus rounding costs at most \(5/k\), with the diagonal included. Replacing the resulting cell masses by \(1/M\) has total variation \(O(1/k)\), since the off-diagonal discrepancy per cell is \(2/[k^2(k+1)]\) and the two diagonal masses are each \(O(1/k)\). This last comparison costs \(O(1/k)\) in ordinary \(W_1\) on \([0,1]\). The triangle inequality proves the theorem.
