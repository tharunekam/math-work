# Exact zero-price benchmark for the next crossover

This calculation fixes the first three orders of the normalized transform directly from the [original no-death queue](../queue-cayley.md), without a limiting moment argument. At spectral price \(u=0\), for **all** \(m>k\) and \(n\ge k\), put \(\theta=k/m\), \(\alpha=m/(m-1)\) and use the actual first death moment \(r_k=v_{k,1}\). Then
\[
 \frac{Z(1)}{(1+\theta r_k)^k}
  =\left(\frac{\theta}{\alpha^k-1}\right)^k
       \prod_{j=1}^k(1-j/m)^{-1}.
\]

Indeed the physical transform at zero is one. The no-death term equals the reciprocal of the product displayed above, so its removal gives exactly \(Z(1)=\prod(1-j/m)^{-1}\). The degree-one binomial row reduces to \(j r_j=\alpha(j-1)r_{j-1}+\alpha j/k\). At \(j=k\), summing the resulting arithmetic-geometric series yields the identity \(1+\theta r_k=(\alpha^k-1)/\theta\). It includes the initial row \(k=1\).

For \(0<\theta\le\theta_0<1\), logarithms give
\[
 \log\frac{Z(1)}{(1+\theta r_k)^k}=k\, T(\theta)+O_{\theta_0}(\theta),\qquad
 T(\theta)=1+\frac{1-\theta}{\theta}\log(1-\theta)
                 -\log\frac{e^\theta-1}{\theta}.
\]
The right Riemann sum for \(-\log(1-\theta s)\) differs from \(k\) times its integral on \([0,1]\) by at most \(-\log(1-\theta)=O_{\theta_0}(\theta)\). Also \(k\log\alpha=\theta+O_{\theta_0}(\theta^2/k)\). Because \(e^\theta-1\ge\theta\), replacing \(\alpha^k-1\) by \(e^\theta-1\) in its logarithm incurs \(O_{\theta_0}(\theta/k)\). Both constants are independent of \(k,m,n\).

In particular \(T(\theta)=\theta^2/8+\theta^3/12+O(\theta^4)\). This independently gives the Gaussian exponent \(L^2/8\) at \(\sqrt{k}\theta\to L<\infty\), matching the [crossover review](GAUSSIAN_CROSSOVER_REVIEW.md). At the subsequent scale \(k^{1/3}\theta\to H<\infty\) (longer dimension of order \(k^{4/3}\) for positive \(H\)), the ratio in the first display, further divided by \(\exp(k\theta^2/8)\), tends to \(\exp(H^3/12)\). A second-order approximation with the *limiting* variance \(1/4\) alone misses this correction. This benchmark is at a single real price; it proves no further extension of the complex zero-free disk.
