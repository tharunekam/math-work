# A polynomial bound for the Fourier transform of prime odds on a dyadic interval

## Statement

Write \(e(t)=\exp(2\pi i t)\). Fix \(0<c<d\) and \(0<\delta<A\). For all sufficiently large real \(Q\), all real \(\xi\) with \(Q^\delta\le|\xi|\le Q^A\), and every interval \(I\subset[cQ,dQ]\),
\[
 \left|\sum_{p\in I}\frac{e(\xi Q\log(p/(p-1)))}{p-1}\right|
       \ll_{c,d,\delta,A} \frac{Q^{-\eta}}{\log Q}.
 \tag{1}
\]
Either choice of included endpoints is allowed. One elementary choice is
\[
 K=\lceil4A\rceil+4,\qquad
 h_0=\min\left\{\frac{\delta}{4},\frac1{16},
                    \frac1{8(2^K-2)}\right\},\qquad \eta=h_0/4 .
\]
The full block has prime odds mass \((\log(d/c)+o(1))/\log Q\). Thus its characteristic function is \(O(Q^{-\eta})\) in the indicated frequency range.

## An incomplete exponential sum estimate

Let \(Q^{1/4}\le M\ll Q\), \(Q^{\delta/2}\le T\le Q^A\), and let \(J\subset[M,2M]\) be any interval. Suppose for each \(2\le k\le K\) that throughout \(J\) the derivative \(f^{(k)}\) has fixed sign and
\[
 |f^{(k)}(y)|\asymp_k TM^{-k}
 \tag{2}
\]
with uniform comparison constants. Then
\[
 \left|\sum_{m\in J\cap\mathbb Z}e(f(m))\right|\ll M Q^{-h_0}.
 \tag{3}
\]
The classical van der Corput derivative estimate bounds the normalized sum by
\[
 \ll_k \lambda^{1/(2^k-2)}
       + M^{-2^{\,2-k}}\lambda^{-1/(2^k-2)},\qquad
       \lambda\asymp_k T M^{-k}.
 \tag{4}
\]
Indeed, on an interval of length \(L\le M\) the unnormalized terms have length factors \(L\) and \(L^{1-2^{2-k}}\), both nondecreasing. Translation and integer endpoint rounding cost at most a constant, absorbed by (3). This gives one estimate for every cutoff in the same dyadic box. The comparison in (2) lets us apply the usual positive derivative version to \(f\) or \(-f\).

Put \(u=\log T/\log M\) and \(k=\max(2,\lceil u+1/2\rceil)\), so \(k\le K\). For \(k=2\), (4) is \(O(T^{1/2}/M+T^{-1/2})\), bounded by \(O(M^{-1/4}+Q^{-\delta/4})\) since \(u\le3/2\). For \(k\ge3\), \(1/2\le k-u<3/2\). The first term is at most \(O_k(M^{-1/(2(2^k-2))})\). In the second term the numerator of the exponent saving in base \(M\), after multiplying by \(2^k-2\), is
\[
 (2^k-2)2^{\,2-k}-(k-u)=4-2^{3-k}-(k-u)>3/2 .
\]
Since \(M\ge Q^{1/4}\), (3) follows. The classical derivative estimate appears as equation (1) in [D. R. Heath-Brown, *A New k-th Derivative Estimate for Exponential Sums via Vinogradov's Mean Value*](https://arxiv.org/abs/1601.04493). Only that classical estimate is used here.

## The derivatives of the exact phase

Write \(F(t)=\xi Q\log(t/(t-1))\). For \(m\asymp M,\ n\asymp N,\ MN\asymp_{c,d} Q\), the absolutely convergent series
\[
 F(mn)=\xi Q\sum_{j\ge1}\frac{m^{-j}n^{-j}}{j}
\]
can be differentiated any fixed number of times. Differentiation \(k\) times in \(m\) multiplies each \(m^{-j}\) by \((-1)^k j(j+1)\cdots(j+k-1)m^{-k}\). The terms have one sign. The \(j=1\) term gives the lower bound in (2) with \(T=|\xi|\), and the remaining absolute series gives the upper bound with a constant depending on \(k,c,d\).

For a pair \(n,n'\in[N,2N]\), \(n\ne n'\), the \(k\)-th derivative of \(F(mn)-F(mn')\) has the same property, with
\[
 T=|\xi|\,|n-n'|/N .
 \tag{5}
\]
Indeed \(n^{-j}-n'^{-j}\) has the same sign for every \(j\). For \(j=1\) its magnitude is \(|n-n'|/(nn')\asymp |n-n'|/N^2\). For every \(j\), the mean value theorem bounds its magnitude by \(j|n-n'|N^{-j-1}\). After division by the size of the first term, the resulting series is bounded by a constant times \(\sum_{j\ge1}(j+k)^k(MN)^{1-j}\), which is bounded uniformly for large \(Q\). This proves (2) without a Taylor approximation in \(\xi\).

## Removing the prime restriction

We first prove, uniformly over all \(I\subset[cQ,dQ]\),
\[
 \left|\sum_{n\in I}\Lambda(n)e(F(n))\right|\ll Q^{1-\eta}.
 \tag{6}
\]
Use Dirichlet convolution, write \(\mathbf 1(n)=1\), and use subscripts \(\le U,>U\) for restrictions of arithmetic functions. Set \(U=V=\lfloor Q^{1/3}\rfloor\). The identity
\[
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le V}*\mathbf1
          +\Lambda_{\le V}+(\mu_{>U}*\mathbf1)*\Lambda_{>V}
 \tag{7}
\]
follows from \(\mu*\log=\Lambda,\ \mathbf1*\Lambda=\log,\ \mu*\mathbf1=\mathbf1_{\{1\}}\). This is Vaughan's identity. The isolated \(\Lambda_{\le V}\) has no support in \(I\) for sufficiently large \(Q\). See also the [Encyclopedia of Mathematics entry](https://encyclopediaofmath.org/wiki/Vaughan_identity).

The first two terms in (7) lead to outer variables \(r\le U\) and \(r\le UV\) respectively. Their outer coefficients satisfy \(|\mu(r)|\le1\) and \(|(\mu_{\le U}*\Lambda_{\le V})(r)|\le\sum_{v\mid r}\Lambda(v)=\log r\). For fixed \(r\) the inner variable \(m\) satisfies \(rm\in I\). It belongs to \(O_{c,d}(1)\) dyadic boxes of scale \(M\asymp_{c,d}Q/r\gg_{c,d}Q^{1/3}\). Intersecting a box with the product restriction gives a single interval, including when an upper endpoint of \(I\) varies. Apply (3) with \(T=|\xi|\). Partial summation handles the factor \(\log m\) in the first term at a cost \(O(\log Q)\). Summing \(O((Q/r)Q^{-h_0})\) with the indicated logarithmic factors gives \(O_{c,d,\delta,A}(Q^{1-h_0}\log^2 Q)\) in total.

For the last term put \(a_m=(\mu_{>U}*\mathbf1)(m)\), \(b_n=\Lambda_{>V}(n)\). Then \(m>U,\ n>V,\ |a_m|\le\tau(m),\ |b_n|\le\log n\). Subdivide into dyadic boxes \(m\in[M,2M),\ n\in[N,2N)\). Each occupied box has \(MN\asymp_{c,d}Q\) and \(M,N\gg Q^{1/3}\), hence \(M,N\ge Q^{1/4}\) for large \(Q\). In one box let \(S\) be the bilinear sum including the indicator of \(mn\in I\). Cauchy–Schwarz in \(m\), the divisor bound, and expansion of the square give for any \(\epsilon>0\)
\[
 |S|^2\ll_\epsilon M Q^\epsilon
       \sum_{n,n'\in[N,2N)}
       \left|\sum_{m\in J(n,n')}e(F(mn)-F(mn'))\right|.
\]
Here \(J(n,n')=[M,2M)\cap (I/n)\cap(I/n')\) is an interval. The factor \(Q^\epsilon\) absorbs both \(\sum |a_m|^2/M\) and the two \(b\) factors after choosing the divisor-bound exponent sufficiently small.

There are \(O(N^2 Q^{-\delta/2}+N)\) pairs with \(|n-n'|\le NQ^{-\delta/2}\), including the diagonal. Their inner sums are \(O(M)\). For all other pairs the parameter in (5) lies in \([Q^{\delta/2},Q^A]\), and (3) gives \(O(MQ^{-h_0})\). Thus
\[
 |S|^2\ll_\epsilon M^2 N^2 Q^\epsilon
             (Q^{-\delta/2}+N^{-1}+Q^{-h_0}).
\]
Both of the first two terms are \(O(Q^{-h_0})\). Summing over \(O(\log^2 Q)\) boxes and choosing \(\epsilon\) small compared to \(h_0\) proves (6) with \(\eta=h_0/4\).

## Returning to odds and truncating the block

Prime powers \(p^j\) with \(j\ge2\) contribute \(O_{c,d}(Q^{1/2}\log^2 Q)\) to (6), by counting powers separately for \(2\le j\le\log_2(dQ)\). Therefore (6) holds with the sum restricted to primes and weight \(\log p\). On \([cQ,dQ]\), \(g(t)=1/((t-1)\log t)\) is positive, decreasing, and bounded by \(O(1/(Q\log Q))\). Partial summation with (6) applied to every prefix of \(I\) proves (1). Partial summation of the ordinary prime number theorem gives the full-block mass stated above.

For a shorter interval with positive odds mass \(W(I)=\sum_{p\in I}(p-1)^{-1}\), (1) gives a locally normalized upper bound \(O(Q^{-\eta}/(W(I)\log Q))\). In particular, suppose \(|I|\ge Q^{1-\beta}\) for fixed \(0<\beta<\eta\). The prime number theorem in short intervals gives \(W(I)\gg |I|/(Q\log Q)\) uniformly, so the locally normalized bound is \(O(Q^{-\eta+\beta})\). This use needs only a short-interval prime number theorem with a fixed exponent below \(1-\beta\), for instance [Guth and Maynard, *New large value estimates for Dirichlet polynomials*](https://arxiv.org/abs/2405.20552). Fixed fractional bands and endpoints that remove a fixed fraction can use the ordinary prime number theorem alone. Intervals consisting of one prime have locally normalized absolute value one. More generally the phase varies by at most \(O_{c,d}(|\xi|\,|I|/Q)\), which explains the obstruction to a uniform locally normalized bound on arbitrarily short intervals.
