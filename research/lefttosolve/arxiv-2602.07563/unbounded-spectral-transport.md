# Ordinary Wasserstein convergence through order four

Keep the notation of the [finite quantitative spectral law](quantitative-spectral-law.md). Write \(L=\log k,\ l=\log\log k\) in bounds for sufficiently large \(k\). The empirical reciprocal numerator roots \(\mu\) converge to the explicit continuous law \(\nu_{k/m,k/n}\) even in ordinary Euclidean Wasserstein distance of order four, uniformly in the two board dimensions. With absolute constants,
\[
 W_1(\mu,\nu_{k/m,k/n})\le C\log^2(2k)/k,\quad
 W_2(\mu,\nu_{k/m,k/n})\le C\log(2k)/\sqrt{k},\quad
 W_4(\mu,\nu_{k/m,k/n})\le C(l/L)^{1/4}.
\]
For fixed \(1\le b\le4\) the estimates below give the intermediate orders. In particular all absolute spectral moments through fourth order are uniformly integrable along any sequence \(k\to\infty\). The first-order bound cannot be improved to \(o(1/k)\) uniformly, even if one uses the bounded transportation distance instead.

## Counting large reciprocal outliers

Let \(A(s)\) count the eigenvalues \(|\lambda|\ge s\) with multiplicities. The [centered exponential-moment bound](uniform-complex-tilt.md) gives constants \(\delta,K>0\) such that \(E e^{t(Y-EY)}\le e^{Kkt^2}\) for real \(|t|\le\delta\). Fix \(s_0>2/\min(\delta,1)\). On the circle \(|u|=2/s,\ s\ge s_0\), the logarithm of the modulus of the centered transform is at most \(4Kk/s^2\), because the modulus is bounded by the transform at \(\Re u\). The center value is one and the original rational denominator has no pole in this disk. Each eigenvalue of modulus at least \(s\) gives a zero at radius at most \(1/s\), contributing at least \(\log 2\) to Jensen's sum. Hence
\[
       A(s)\le 4Kk/(s^2\log 2)\qquad(s\ge s_0).
\]
Jensen on circles meeting a zero follows by radial limits. The uniform origin zero-free disk from the same concentration and cumulant proof also implies
\[
       B:=\max_j|\lambda_j|\le C\sqrt{kl/L}.
\]

For fixed \(b\ge1\), the tail \(b\)-moment is exactly \(s_0^b A(s_0)+\int_{s_0}^\infty b s^{b-1}A(s)\,ds\) before dividing by \(N\). Thus the normalized tail is \(O_b(1/k)\) for \(b<2\), \(O(\log(2k)/k)\) for \(b=2\), and \(O_b((1+B^{b-2})/k)\) for \(b>2\). At \(b=4\) the latter is \(O(l/L)\). These bounds remove the unbounded-cost difficulty created by rare faraway complex eigenvalues.

Inside the fixed disk \(|\lambda|\le s_0\), the \(b\)-th power of the distance from an eigenvalue to its angular projection in \([0,1]\) is bounded by \(C_b g(\lambda)\), where \(g\) is its confocal elliptic coordinate in the finite quantitative proof. Use the direct \(O(g)\) displacement for \(g\le1\), and boundedness for \(g>1\). The normalized sum of \(g\) is \(O(\log(2k)/k)\). The compact interval component has \(W_b^b\le W_1=O(\log^2(2k)/k)\). Gluing the couplings and using the triangle inequality proves, uniformly,
\[
 W_b^b\le C_b\left[\frac{\log^2(2k)}k+
 \begin{cases}k^{-1},&1\le b<2,\\
 k^{-1}\log(2k),&b=2,\\
 k^{-1}(1+B^{b-2}),&2<b\le4.\end{cases}\right]
\]
This gives the three stated rates. It makes no assertion about a uniform bound on every finite eigenvalue.

## A lower bound on the finite-board error

Fix \(k\ge2\) and send both \(m,n\) to infinity. The probability of the path with no deaths is \(\prod_{i=1}^k(1-i/m)\to1\). On it the holding scales are \(ni/[k(n-k+i)]\to i/k\), and on any fixed \(|u|\le R<1\) all trajectory transforms are uniformly bounded by \((1-R)^{-2k}\). Therefore \(F(u)\to\prod_{i=1}^{k}(1-iu/k)^{-1}\) uniformly on compact subdisks. The full triangular denominators tend to \(\prod_{q=1}^k(1-qu/k)^{k-q+1}\), since their \((i,d)\) entries tend to \((i-d)/k\). Multiplication gives the limiting numerator \(\prod_{q=1}^{k-1}(1-qu/k)^{k-q}\). Coefficient convergence follows from fixed degree and interpolation at \(N+1\) distinct points. The corresponding monic characteristic polynomials, and hence their root multisets, converge.

The limiting real eigenvalue array has \(q/k\) repeated \(k-q\) times. Its first empirical moment is \((k+1)/(3k)\). Meanwhile \(\nu_{k/m,k/n}\) tends to the law of \(X-Y\), of mean \(1/3\), by bounded convergence. The bounded 1-Lipschitz test \(z\mapsto\max(0,\min(1,\Re z))\) is also admissible for the truncated cost. Its limiting discrepancy is exactly \(1/(3k)\). Hence the supremum over finite dimensions of either the bounded or ordinary first Wasserstein error is at least \(1/(3k)\) for each \(k\ge2\).
