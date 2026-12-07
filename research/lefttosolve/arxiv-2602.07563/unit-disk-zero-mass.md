# All-rank control of the total inward displacement of numerator zeros

For every \(1\le k\le m,n\), normalize \(u=kz/(mn)\) and let \(P(0)=1\) be the cleared numerator in the matching recurrence. Count its complex zeros \(\zeta\) with multiplicities. Then
\[
 \sum_{|\zeta|<1}\log(1/|\zeta|)\le (2k-1)\log(2)/2 .
\]
In particular the number of numerator zeros in \(|u|\le r<1\) is at most \((2k-1)\log(2)/(2\log(1/r))\). For \(k\to\infty\), those zeros constitute a vanishing fraction of the \(k(k-1)/2\) eigenvalues of the [compressed numerator matrix](SPECTRAL_REDUCTION.md) after reciprocal transformation. More precisely the empirical eigenvalue measures are tight and every subsequential limit is supported in the closed unit disk. This controls spectral distributions while leaving the conjectured individual bound on every eigenvalue unresolved.

## Positive holding paths and Jensen's formula

Write \(F(u)=E\exp[u(mn/k)C]\). The original finite death queue represents \(F\) as a positive probability mixture of products of reciprocal factors \(1-\alpha u\) in the denominator. Each real holding scale satisfies \(0<\alpha\le1\). There are at most \(2k-1\) positive holdings on any trajectory. With a finite last horizon, at most \(k\) stage exits and \(k\) deaths occur. If both numbers reach \(k\), the population has reached zero before its last stage exit and this last holding has zero reward. In the infinite-last-horizon case there are at most \(k-1\) stage exits and \(k\) deaths. No assumption about independence between distinct paths is required.

Fix \(0<R<1\). For \(\cos\theta\le0\) every factor satisfies \(|1-\alpha R e^{i\theta}|\ge1\). For \(\cos\theta>0\) use
\[
 |1-\alpha R e^{i\theta}|^2=(\alpha R-\cos\theta)^2+\sin^2\theta\ge\sin^2\theta.
\]
Averaging the absolute product bounds over trajectories shows \(\log|F(Re^{i\theta})|\le0\) on the first semicircle and \(\log|F(Re^{i\theta})|\le -(2k-1)\log|\sin\theta|\) on the other, apart from the harmless endpoint \(\theta=0\). The integral of \(-\log|\sin\theta|\) on \((-\pi/2,\pi/2)\) is \(\pi\log 2\). Indeed if \(I=\int_0^{\pi/2}\log\sin x\,dx\), reflection gives the same cosine integral; doubling and using \(\sin(2x)=2\sin x\cos x\) yields \(2I=I-(\pi/2)\log 2\).

There is no denominator zero in \(|u|<1\), and \(F(0)=1\). Jensen's formula gives
\[
 \sum_{|\zeta|<R}\log(R/|\zeta|)
    =\frac1{2\pi}\int_{-\pi}^{\pi}\log|F(Re^{i\theta})|\,d\theta
    \le (2k-1)\log(2)/2.
\]
Take \(R\uparrow1\) along radii avoiding zeros. Cleared numerator zeros inside the open disk coincide with transform zeros since every denominator factor is nonzero there.

## Spectral interpretation

For the \(N=k(k-1)/2\) dimensional quotient \(D\), the normalized characteristic determinant is \(P(u)=\det(I-uD)\), including zero eigenvalues if the leading coefficient vanishes. Thus \(\sum_\lambda \log^+|\lambda|\le(2k-1)\log(2)/2\), where zero eigenvalues contribute zero. For fixed \(\varepsilon>0\) the fraction outside \(|\lambda|\le1+\varepsilon\) is at most \((2k-1)\log(2)/[2N\log(1+\varepsilon)]\), which tends to zero uniformly in \(m,n\ge k\). The same holds when \(\varepsilon=\varepsilon_k\downarrow0\) and \(k\varepsilon_k\to\infty\). Taking each fixed \(\varepsilon>0\) and using the open-set inequality for weak limits proves the support assertion. The large-\(k\) bound with, for example, fixed radius two, and the compactly supported finitely many earlier empirical measures give tightness along every sequence \(k\to\infty\).
