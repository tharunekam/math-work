# Uniform frequency decay for incomplete prime-odds transforms

Take \(0<c<d\), \(A>0\), \(Q\) sufficiently large, and \(I\subset[cQ,dQ]\) any interval. Write \(e(u)=\exp(2\pi i u)\), \(\phi_Q(t)=Q\log(t/(t-1))\), and
\[
 B_{Q,I}(\xi)=\log Q\sum_{p\in I}\frac{e(\xi\phi_Q(p))}{p-1}.
\]
There is a constant \(\kappa_A>0\) such that, uniformly in \(I\),
\[
 |B_{Q,I}(\xi)|\ll_{c,d,A}(1+|\xi|)^{-\kappa_A}
 \qquad (|\xi|\le Q^A).
 \tag{1}
\]
This strengthens the fixed lower frequency result in the companion proof [*A polynomial bound for the Fourier transform of prime odds on a dyadic interval*](https://api.github.com/repos/tharunekam/math-work/git/blobs/dd2b2ed4f7f419a5b65dfd67475ddfdcd7ae49c5). The normalization in (1) is comparable to division by the mass of the entire interval \([cQ,dQ]\).

## A quantitative form of the dyadic estimates

Put \(K=\lceil4A\rceil+4\) and \(b=\min(1/16,1/[8(2^K-2)])\). The companion's classical derivative calculation gives, whenever \(Q^{1/4}\le M\ll Q\), \(1\le T\le Q^A\) and the derivatives satisfy (2) there,
\[
 \sup_{J\subset[M,2M]}
 \left|\sum_{m\in J\cap\mathbb Z}e(f(m))\right|
 \ll_{c,d,A} M\bigl(Q^{-b}+T^{-1/2}\bigr).
\]
Indeed \(k=\max(2,\lceil \log T/\log M+1/2\rceil)\) gives \(O(M(Q^{-1/16}+T^{-1/2}))\) at \(k=2\), and \(O(M Q^{-b})\) at \(k\ge3\). The \(k\)-th derivative hypothesis is required on the summation interval, with comparison constants uniform across intervals.

Use the same Vaughan decomposition as in the companion. Suppose \(2\le|\xi|\le Q^A\). Type I sums have \(T=|\xi|\) and cost \(O(Q\log^2Q(Q^{-b}+|\xi|^{-1/2}))\). In a Type II box \(m\sim M,n\sim N\), the coefficients satisfy \(|a_m|\le\tau(m)\), \(|b_n|\le\log(2dQ)\). Use
\[
 \sum_{m\sim M}|a_m|^2\ll M(1+\log M)^3.
\]
This follows from \(\tau(m)^2\le d_4(m)\) by comparison on prime powers. Indeed \((a+1)^2\le\binom{a+3}{3}\) for all integers \(a\ge0\). Summing the fourfold divisor convolution and bounding three of its harmonic sums proves the displayed bound.

There are \(O(N^2|\xi|^{-1/2}+N)\) pairs with \(|n-n'|\le N|\xi|^{-1/2}\). For every other pair the effective parameter \(T=|\xi||n-n'|/N\) is at least \(|\xi|^{1/2}\). Cauchy–Schwarz and the differentiated estimate therefore bound the square of the box sum by
\[
 \ll M^2N^2(\log Q)^5
       (|\xi|^{-1/2}+N^{-1}+Q^{-b}+|\xi|^{-1/4}).
\]
Since \(N\ge Q^{1/4}\) and \(MN\asymp Q\), summing the square roots for \(O(\log^2 Q)\) boxes, removing prime powers, and partially summing the prime logarithms as in the companion gives
\[
 |B_{Q,I}(\xi)|\ll_{c,d,A} (\log Q)^5
       (Q^{-b/2}+|\xi|^{-1/8}).
 \tag{2}
\]
The total exponent \(5\) covers \(5/2\) from Cauchy–Schwarz and two from the number of boxes. Consequently (1) holds for \((\log Q)^{80}\le|\xi|\le Q^A\) with \(\kappa_A=\min(1/16,b/(4A))\).

## The overlap with the prime number theorem

The classical prime number theorem with a zero-free region gives an absolute \(a>0\) with \(\vartheta(t)=t+O(t\exp(-a\sqrt{\log t}))\). Put \(g(t)=1/((t-1)\log t)\). Partial summation against \(\vartheta\) on \(I\) yields
\[
 \sum_{p\in I}\frac{e(\xi\phi_Q(p))}{p-1}
 =\int_I e(\xi\phi_Q(t))g(t)\,dt
   + O_{c,d}\!\left(\frac{(1+|\xi|)\exp(-a'\sqrt{\log Q})}{\log Q}\right)
\]
for a fixed \(a'>0\). Uniformity in the endpoints follows from
\(\sup |g|+\int_I |g'|\ll1/(Q\log Q)\) and \(\sup|\phi_Q'|\ll1/Q\). Single endpoint values of \(\vartheta\) satisfy the same error estimate, so either half-open convention is allowed.

For \(\xi\ne0\), integrate by parts against \(e(\xi\phi_Q(t))\). The ratio
\[
 \frac{g(t)}{\phi_Q'(t)}=-\frac{t}{Q\log t}
\]
is monotone for large \(t\), with absolute value \(O_{c,d}(1/\log Q)\). Its boundary terms and total variation give a bound \(O_{c,d}(1/(|\xi|\log Q))\) for the integral. Consequently
\[
 |B_{Q,I}(\xi)|\ll_{c,d} |\xi|^{-1}
          +(1+|\xi|)\exp(-a'\sqrt{\log Q}).
\]
For \(2\le|\xi|\le(\log Q)^{80}\) this is \(O(|\xi|^{-1})\). Frequencies of absolute value at most two follow from the ordinary prime number theorem and the absolute total mass. This completes (1).

After division by the full-block odds, the same estimate bounds the characteristic function for every \(2\le|\xi|\le Q^A\). The constants and threshold for \(Q\) may depend on fixed \(A,c,d\). For an interval of shrinking relative odds mass, normalization by that interval's own mass incurs its reciprocal relative mass as an additional factor.
