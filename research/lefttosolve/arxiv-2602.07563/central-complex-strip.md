# A growing Gaussian range and complex nonvanishing in every rectangle

Let \(Y=(mn/k)C\) for the minimum size-\(k\) matching cost \(C\) of the independent unit-exponential board. Set \(W=Y-EY,\ \sigma^2=\operatorname{Var}Y,\ L=\log k\). Take the largest even integer \(p\le L/(1000\log L)\). Uniformly over \(m,n\ge k\), for all sufficiently large \(k\), the MGF of \(Y\) has no zero in
\[
 |\Re u|\le pL/(100k),\qquad |\Im u|\le \sqrt p/(10\sigma).
\]
In particular an origin-centered rectangle of half-widths \(c(\log k)^2/(k\log\log k)\) in the real direction and \(c\sqrt{\log k/(k\log\log k)}\) in the imaginary direction is zero-free for an absolute \(c>0\). The conjecture on the full unit disk remains open.

Use the previously proved [uniform cumulant and variance bounds](independent-review/growing-traces-and-uniform-clt.md),
\[
 k/8\le\sigma^2\le Vk,\qquad |\kappa_j(Y)|\le k[1000(j+1)]^{20j^2},
\]
where \(V\) is absolute. Given a discrete queue path, \(Y\) is a sum of at most \(2k\) independent exponential holdings whose means are at most one. Coupling with \(2k\) independent unit-mean exponentials gives \(Y\preceq_{\rm st}\operatorname{Gamma}(2k,1)\), also for the square terminal stage where each remaining event is a death. In particular \(EY\le2k\).

## Growing imaginary segments

Put \(U=W/\sigma\). For \(3\le j\le p\),
\[
 |\kappa_j(U)|\le k^{1-j/2}8^{j/2}[1000(j+1)]^{20j^2}\le k^{-j/10}.
\]
Indeed \(20p\log(1000(p+1))+(\log8)/2\le(\log k)/32\) eventually and \(1-j/2+j/32\le-j/10\).

Let \(K(t)=t^2/2+\sum_{j=3}^{p}\kappa_j(U)t^j/j!\). The coefficients of \(\exp K\) through degree \(p\) are \(E[U^j]/j!\) by the moment-cumulant formula. On \(|t|\le\sqrt p\) the absolute higher-order correction in \(K\) is bounded by \(\exp(k^{-1/10}\sqrt p)-1=o(1)\). Thus \(|\exp K(t)|\le\exp(p/2+1)\) there. As \(p\) is even, Cauchy's bound gives \(E|U|^p/p!\le e^{p/2+1}p^{-p/2}\).

If \(|y|\le\sqrt p/10\) is real, the modulus of the integral Taylor remainder of \(e^{iyU}\) after degree \(p-1\) is at most \(|yU|^p/p!\). The analytic remainder of \(\exp K(iy)\) is bounded by \(e^{p/2+1}10^{-p}/(1-1/10)\) using Cauchy's bound on every coefficient. The shared Taylor polynomials and \(\Re K(iy)\ge-p/200-1\) now give
\[
 |Ee^{iyU}-\exp K(iy)|\le 3e^{p/2+1}10^{-p},\qquad
 |Ee^{iyU}|\ge \tfrac12 e^{-p/200-1}
\]
for all sufficiently large \(k\).

## Complex tilts

Suppose \(|x|\le pL/(100k)\). The modulus of the difference of the centered transforms at \(x+iy/\sigma\) and \(iy/\sigma\) is at most \(E|e^{xW}-1|\). The part of this expectation on \(|W|\le k^{3/4}\) is at most \(\exp(|x|k^{3/4})-1\le k^{-1/4+o(1)}\). Markov's inequality, the even-moment bound, \(p!\le p^p\) and \(\sigma^2\le Vk\) imply
\[
 \Pr(|W|>k^{3/4})\le
 \left(e^{1/2+1/p}\sqrt{Vp}\,k^{-1/4}\right)^p
 \le \exp[-(1/4-o(1))pL].
\]
For all sufficiently small \(|x|\), the Gamma domination yields \(E e^{2xW}\le\exp(5k|x|)\). For \(x\ge0\) use \((1-2x)^{-2k}\). For \(x<0\) use \(Y\ge0\) and \(EY\le2k\). By Cauchy–Schwarz the remaining part of the expectation is at most
\[
 (1+e^{5k|x|/2})\Pr(|W|>k^{3/4})^{1/2}
 \le 2\exp[-(1/10-o(1))pL].
\]
Both errors are \(o(e^{-p/200})\) because \(p=o(L)\). The imaginary-axis lower bound therefore persists throughout the rectangle. Multiplication by \(\exp(u EY)\) restores the actual transform. All estimates are uniform in the board dimensions.
