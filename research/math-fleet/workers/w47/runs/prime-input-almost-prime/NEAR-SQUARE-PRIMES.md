# Genuine prime witnesses near every target in almost all prime-root square intervals

Let \(0.73<\delta<1\), \(M\to\infty\) and \(H=\lceil M^\delta\rceil\). For any \(\varepsilon>0\), all but \(O_{\varepsilon}(M^{2.46-2\delta+\varepsilon})\) integers \(m\in[M,2M]\) have the following property simultaneously for every integer \(n\in[m^2,(m+1)^2)\). There are indices \(i,j>1\), an odd \(F_j\), and odd primes \((m-1)^2<p<q<m^2\) such that, for \(a=F_i+F_j^2\),

\[
 n-H\le p+a<n<q+a\le n+H,
 \qquad F_i\ge m/8,\qquad m/256<F_j^2\le m/16.
\]

Thus both represented integers have actual prime residuals and the same pair of indices. Both indices grow with \(m\). At \(\delta=3/4\) the exceptional bound is \(O_{\varepsilon}(M^{0.96+\varepsilon})\). For sufficiently small fixed \(\varepsilon\), this is \(o(M/\log M)\), so the result holds for a relative density one of prime roots, including among primes in each fixed reduced arithmetic progression. The statement gives two-sided approximation to \(m^2+2\). It leaves the exact value at this target open.

## Exceptional prime gaps

Julia Stadlmann's Theorem 1 gives \(\sum_{p_\nu\le X}(p_{\nu+1}-p_\nu)^2\ll_\eta X^{1.23+\eta}\) for every \(\eta>0\). Call a root bad if its open preceding-square interval contains a block of \(H\) successive integers with no prime. Choose one such block for each bad root. The blocks are disjoint because their square intervals are disjoint. Each lies in one gap between successive primes, whose left endpoint is at most \(4M^2\). If \(c\) chosen blocks lie in a gap of length \(g\), their cardinalities give \(cH\le g\). When \(c>0\) this also gives \(H\le g\), hence \(cH^2\le g^2\). Summing gives the claimed count, using \(X=4M^2\) and \(\eta=\varepsilon/2\). [Stadlmann, *On the mean square gap between primes*, Theorem 1](https://arxiv.org/pdf/2212.10867)

## Choice of Fibonacci indices

Write \(y=\lfloor\sqrt{\lfloor m/16\rfloor}\rfloor\) and take the largest \(k\) with \(F_k\le y\). Adjacent Fibonacci numbers are coprime, so at least one of \(F_k,F_{k-1}\) is odd. Choose its index \(j\). Consecutive Fibonacci values increase by a factor at most two, whence \(F_j\le y<F_{k+1}\le4F_j\). Squaring the integral bounds on \(y\) gives \(16F_j^2\le m<256F_j^2\).

Put \(A=F_j^2\) and \(s=n-m^2\). Take the first \(F_i>s+\lfloor m/4\rfloor-A\). For \(k\ge3\), the recurrence implies \(3F_{k+1}\le5F_k\). Consequently \(F_i\ge m/8\) and

\[
 s+\lfloor m/4\rfloor \le A+F_i\le s+7m/4.
\]

The integer \(x=n-A-F_i\) lies inside the preceding-square interval with room for \(H\) integers on either side, for all large \(M\). Each of \([x-H,x)\) and \([x+1,x+1+H)\) contains a prime for every good root. Translating those primes by \(A+F_i\) proves the inequalities.

`NearSquarePrimeWitness.lean` states the finite transfer for every good root and the squared-capacity bound. `NearSquarePacking.lean` proves the finite-set packing argument for disjoint blocks and the odd Fibonacci selection. The published asymptotic prime-gap estimate enters the analytic deduction above.
