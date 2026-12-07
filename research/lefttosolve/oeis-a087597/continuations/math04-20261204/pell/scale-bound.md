# Size of the adjacent-digit difference on triangular inputs

For every \(\varepsilon>0\), all sufficiently large triangular integers \(m\) satisfy
\[
 D(m)>m^{1/2-\varepsilon}.
\]
The exponent is sharp:
\[
 \liminf_{m\to\infty,\ m\text{ triangular}}
 \frac{\log(1+D(m))}{\log m}=\tfrac12.
\]
This gives a necessary size condition for any unbounded positive construction. It makes no triangularity assertion for the outputs.

Write \(L\) for the decimal length, \(d\in\{1,\ldots,9\}\) for the first digit and \(h\) for the length of the initial run of that digit. If \(h<L\), the first nonzero adjacent difference occurs at the end of that run, so \(10^{L-h-1}\le D(m)\). Sharing the first \(h\) digits with \(d.\overline{d}\times10^{L-1}\) gives
\[
 |m-(d/9)10^L|\le10^{L-h}\le10D(m).
\]
For \(h=L\), \(m=d(10^L-1)/9\) and the same difference is at most one. The bound by \(10(D(m)+1)\) therefore holds universally.

Set \(x^2=8m+1\), \(L=2k+r\), \(r\in\{0,1\}\), \(Q=10^k\) and \(\alpha=\sqrt{8d10^r/9}\). Dividing the last estimate for \(|x^2-\alpha^2 Q^2|\) by \(Q(x+\alpha Q)\) gives
\[
 \left|\alpha-\frac{x}{Q}\right|\ll\frac{1+D(m)}{Q^2}.
\]
The implicit constant is uniform since \(d,r\) take finitely many values. If there were infinitely many \(m\) with \(D(m)\le m^{1/2-\varepsilon}\), pass to fixed \(d,r\) and, if needed, reduce to \(0<\varepsilon<1/2\). Since \(m\asymp Q^2\), the right side is \(O(Q^{-1-2\varepsilon})\). For irrational algebraic \(\alpha\), Ridout's theorem gives only finitely many reduced fractions \(p/q\) with denominator supported on \(\{2,5\}\) and \(|\alpha-p/q|<q^{-1-\varepsilon}\). Reducing \(x/Q\) preserves that support and can only decrease the denominator, so the inequality applies for large \(Q\). The reduced fractions are infinitely many as the error tends to zero at an irrational limit. This is a contradiction. [D. Ridout, *Rational approximations to algebraic numbers*, Mathematika 4 (1957), 125–131](https://doi.org/10.1112/S0025579300001182)

For rational \(\alpha\), the only \((r,d)\) are \((0,2),(0,8),(1,5)\), with \(\alpha=4/3,8/3,20/3\) respectively. The distance of \(\alpha Q\) from every integer is at least \(1/3\). This too contradicts the bound. For sharpness, take the decimal input consisting of \(k\) copies of 2 followed by \(k\) copies of 1. Its value and discriminant are
\[
 m_k=(2\cdot10^{2k}-10^k-1)/9,\qquad
 8m_k+1=((4\cdot10^k-1)/3)^2.
\]
The displayed root is an odd integer and \(D(m_k)=10^{k-1}\). This is a limiting example for the size statement alone. If \(D(m)=T_j\) in a hypothetical unbounded full-root family, then \(j\ge m^{1/4-o(1)}\). The threshold obtained using Ridout is ineffective.
