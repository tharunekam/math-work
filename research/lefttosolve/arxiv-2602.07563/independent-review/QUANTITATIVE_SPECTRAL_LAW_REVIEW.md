# Independent review of the quantitative spectral law

I verified the [quantitative law](../quantitative-spectral-law.md) at SHA-256 `ce70de86915f36bcb7d1dfd58655634773938c2789da26a26b7cffa85b07a4c8`. For every $m,n\ge k\ge2$ its proof gives $W_{1,d}(\mu,\nu_{k/m,k/n})=O(\log^2(2k)/k)$ with one absolute constant and $d(z,z')=\min(1,|z-z'|)$. The following direct estimates also give explicit constants.

## Algebraic multiplicities and Fourier signs

Write $N=k(k-1)/2$, $M=N+k$, $\delta=1/k$, and $Q_a(w)=(1+w)^2-4aw$. The lifted numerator is precisely $(1+w)^{2k}\prod_{j=1}^N Q_{\lambda_j}$ and its denominator is $\prod_{j=1}^{M}Q_{\alpha_j}$. Each is monic of degree $2M$ and has constant term one. A zero eigenvalue adds both roots at $-1$ and an eigenvalue one adds both roots at $+1$. Padding contributes a further $2k$ copies of $-1$. Common factors give equal log potentials on each side. Every nonunimodular pair has the form $e^{g+i\phi},e^{-g-i\phi}$, $g>0$. Both arguments map to the same point under $b(\phi)=(1+\cos\phi)/2$.

On $|w|=r=e^{-\delta}$ the contribution from a root $z=ae^{i\phi}$ to a nonconstant Fourier coefficient is
$$
 -\frac{1}{2|j|}\exp[-|j|\,|\log(r/a)|]\,e^{-ij\phi}.
$$
Factoring out the larger of $r,a$ and expanding the remaining logarithm proves the formula on either side of $a=r$. At equality the log sine belongs to $L^1$ and has the same coefficient. Thus multiplying the probability-measure difference by $-M/|j|$ gives $\widehat h(j)$ for $h=\log|G|$ at this radius; both empirical angular lists have denominator $2M$. No factor of two or half-weight occurs at an endpoint or on the observation circle.

## Explicit smoothing bound

Put $L=\log\coth(\delta/2)$ and $A=2(2k-1)L$. The holding bound gives $h^+\le A$. Jensen gives $\int h\ge0$, $\|h\|_1\le 2A$, and $\sum_j(g_j-\delta)_+\le A$. A root on the observation circle contributes zero to the last sum and an integrable logarithm to its defining average. For a reciprocal pair the *mean* of its two smoothing heights is
$$
 (|g_j-\delta|+|g_j+\delta|)/2=\max(g_j,\delta).
$$
Therefore the average height on the padded numerator side is exactly $\delta+M^{-1}\sum_j(g_j-\delta)_+$, and the pivot side has constant height $\delta$.

The mean geodesic distance from the center of a single Poisson measure of radius $e^{-s}$ equals the increasing concave function
$$
 C(s)=\frac2\pi\int_0^s\log\coth(v/2)\,dv.
$$
Indeed the Fourier cosine series of $|\theta|$ on $[-\pi,\pi]$ is $\pi/2-(4/\pi)\sum_{j>0,\,j\ \mathrm{odd}}\cos(j\theta)/j^2$. Smoothing and differentiating for $s>0$ gives $(2/\pi)\log\coth(s/2)$, and absolute convergence gives $C(0)=0$. Concavity handles the full height range without a pointwise small-height assumption. The normalized $L^1$ norm of the conjugate Poisson kernel at height $\delta$ is exactly $(2/\pi)L$, by integrating $2r\sin\theta/(1-2r\cos\theta+r^2)$ on $[0,\pi]$. For a 1-Lipschitz real test the common smoothing changes each side by at most $C(\delta)$. The smoothed pairing is at most $(2A/M)(2L/\pi)$, using the Fourier identity and convolution with the almost-everywhere derivative of the test. Hence the ordinary angular Wasserstein distance is bounded by
$$
 T=\frac{\pi k}{M}+C(\delta+A/M)+3C(\delta)+\frac{4AL}{\pi M}.
$$
The first term removes the padded atoms by a direct mixture coupling. All integrals here use probability angular measure.

## Bounded Euclidean cost and cell weights

At height $g$, the true spectral point differs from $b(\phi)$ in real and imaginary coordinates by $(\cosh(g)-1)\cos(\phi)/2$ and $\pm\sinh(g)\sin(\phi)/2$, respectively. For $0\le g\le1$ its norm is at most $\sinh(g)/2\le g$. For $g>1$ the metric is bounded by one. Thus the expected projection cost is at most $N^{-1}\sum_jg_j\le\delta+A/N$ even when a few actual eigenvalues lie far away. The $b$ map has Lipschitz constant $1/2$ in angular distance.

The ordered uniform-square cells have masses $2/k^2$ off the diagonal and $1/k^2$ on it. Replacing them by $1/M$ costs exactly $(k-1)/[k(k+1)]$ in total variation. For the rounding step, $A(x,y)$ is increasing in the first coordinate and decreasing in the second. Assigning zero at the exceptional diagonal corners respects both one-coordinate monotonicities. The off-diagonal upper-lower oscillations split into horizontal and vertical changes; each directional sum is at most $k-1$ by telescoping along its own grid lines. The diagonal cells have total mass $1/k$. This proves the stated $5/k$ rounding cost.

Combining these estimates gives an explicit upper bound for the claimed distance:
$$
 \min\!\left(1,\ \delta+\frac{A}{N}+\frac{T}{2}
                         +\frac5k+\frac{k-1}{k(k+1)}\right).
$$
Since $C(s)=O(s\log(e/s))$ near zero, this gives the asserted uniform rate. The argument uses the bounded metric precisely at the off-segment outliers and does not require tight integrability of their Euclidean first powers.
