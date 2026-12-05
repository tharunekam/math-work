# Prime pairs near the reciprocal curve and first-order mass

Suppose \(F'(x)=L\in(0,\infty)\) at an interior point for the ordinary totient-ratio law. Use \(H=x/h,\ P=H^3\), and all parent patterns through \(P\), as in [the elementary sibling estimate](paired-sibling-first-order.md). Fix \(1/2<\theta_0<\theta_1<1\). From a parent with \(q=r_m/(r_m-x)\) add \(p=q+u\) for any \(q^{\theta_0}\le u\le q^{\theta_1}\). Write

\[
y=f(p),\qquad f(n)=q+\frac{q(q-1)}{n-q}.
\]

Allow both strictly neighboring primes of \(y\) as second choices. For all sufficiently small fixed \(\epsilon\ge0\), the total prefix mass of terminal hits in \([x-h,x+h]\) from **all** these choices with \(y\ge H^{1/2-\epsilon}\) is

\[
\ll_{x,L,\theta_0,\theta_1}
h\left(\epsilon+\frac{\log\log H}{\log H}\right).
\tag{1}
\]

The constant is independent of \(\epsilon\). Thus the whole collection at \(y\ge H^{1/2-o(1)}\) contributes \(o(h)\). In particular, summing resolved neighboring-prime siblings leaves the entire first-order mass unexplained.

## Counting two primes

Let \(U\) be between fixed multiples of \(q^{\theta_0}\) and \(q^{\theta_1}\). There is a fixed \(c>0\) such that, for \(\ell\ge q^{-c}\),

\[
\#\{(n,t): n,t\ \text{prime},\ U<n-q\le2U,\ |t-f(n)|\le\ell,\
             t\asymp q^2/U\}
\ll_{\theta_0,\theta_1} \frac{\ell U}{(\log q)^2}.
\tag{2}
\]

To verify the estimate choose \(\eta=\min(\theta_0-1/2,1/50)/32\), \(c=\eta/4\). Count unrestricted integer pairs with \(d\mid n,\ e\mid t\), ignoring the size restriction on \(t\). For \(d,e\le q^\eta\), the count is

\[
A_{d,e}=\frac{2\ell U}{de}
  +O\!\left((U/d)q^{-\eta/2}+\ell/e\right).
\tag{3}
\]

Indeed \(n=dk\) ranges over an interval of length \(N=U/d\). For \(1\le j\le q^\eta\) the third derivative of \(j f(dk)/e\) has constant sign and absolute size comparable to
\(\lambda=jq(q-1)d^3/(eU^4)\). Weyl differencing with step bound \(\lfloor\lambda^{-1/3}\rfloor\), followed by the second derivative estimate on each difference, bounds the exponential sum divided by \(N\) by
\[
O(\lambda^{1/6}+N^{-1/2}\lambda^{-1/6}).
\]
In detail, the squared normalized bound before choosing the step bound \(D\) is \(O(D^{-1}+(D\lambda)^{1/2}+N^{-1}(D\lambda)^{-1/2})\). Here \(\lambda\ll q^{2-4\theta_0+4\eta}\), the chosen \(D\) is at most \(N\), and \(N^{-1/2}\lambda^{-1/6}\ll e^{1/6}U^{1/6}/q^{1/3}\). Thus both terms are \(O(q^{-2\eta})\). The Erdős–Turán inequality gives discrepancy \(O(q^{-\eta/2})\) for \(f(dk)/e\) modulo 1. The number of multiples of \(e\) in the interval of radius \(\ell\) around \(f(dk)\) is an integer part plus an interval indicator, of mean \(2\ell/e\). The same discrepancy bound holds for closed endpoints, including intervals of integral length. Replacing the number of \(k\)'s by \(U/d\) costs \(O(\ell/e)\) in the main term. This proves (3). The exponential-sum input is the classical van der Corput second derivative estimate. [Graham and Kolesnik, *Van der Corput’s Method of Exponential Sums*, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

For completeness take \(z=q^{\eta/80}\), \(G=\sum_{r\le z}\mu^2(r)/\varphi(r)\gg\log z\). The latter follows from the positive density of squarefree integers and partial summation. Set \(b_r=\mu(r)/(\varphi(r)G)\) for \(r\le z\), and \(\lambda_d=d\sum_{d\mid r\le z}\mu(r/d)b_r\). Then \(\lambda_1=1,\ |\lambda_d|\le d\), and

\[
\sum_{d,e\le z}\frac{\lambda_d\lambda_e}{[d,e]}
 =\sum_{r\le z}\varphi(r)
       \left(\sum_{\substack{d\le z\\r\mid d}}\frac{\lambda_d}{d}\right)^2
 =\sum_{r\le z}\varphi(r)b_r^2=1/G .
\]

The absolute bound uses \(b_r=0\) on nonsquarefree \(r\). All primes counted in (2) exceed \(z\), so their indicators are bounded by the nonnegative weights \((\sum_{d\mid n,\ d\le z}\lambda_d)^2\) and \((\sum_{e\mid t,\ e\le z}\lambda_e)^2\). Sum the product of the weights over the full integer strip. By (3), expanding gives \(2\ell U/G^2+O(z^8(Uq^{-\eta/2}+\ell))\). The error is \(o(\ell U/(\log q)^2)\) for \(\ell\ge q^{-\eta/4}\), proving (2).

## Sum over parents and scales

Use dyadic bins \(q\asymp Q,\ u\asymp U,\ Y=Q^2/U\), so \(y\asymp Y\). The parent weights in a \(Q\)-bin sum to \(O_{x,L}(1/Q)\) by the right-hand annulus argument in the elementary estimate. The pair odds are \(O(1/(QY))\). If \(Y\le C\sqrt H\log H\), a terminal hit requires \(|p_2-y|\le C'Y^2/H\), since its exact offset from \(x\) is \(r_{mp}(p_2-y)/(yp_2)\). For \(Y\ge c' H^{1/2-\epsilon}\), \(Q\gg H^{1/4}\) when \(\epsilon\) is small enough in terms of \(\theta_0\). Choose \(\epsilon\le c/16\) and sufficiently small for this last condition. Then \(C'Y^2/H\gg H^{-2\epsilon}\ge q^{-c}\) for large \(H\). Apply (2), with the band cutoffs enlarged by absolute constants, to see that each joint bin contributes
\[
O\!\left(\frac1Q\frac{1}{QY}\frac{(Y^2/H)U}{(\log Q)^2}\right)
=O\!\left(\frac{h}{(\log H)^2}\right).
\]
This estimate even allows all second primes in the hit interval. There are \(O(\log H)\) parent bins and, at each \(Q\), just \(O(1+\epsilon\log H+\log\log H)\) relevant \(U\)-bins because \(Y=Q^2/U\).

For \(Y>\sqrt H\log H\), count the two closest choices without imposing any hit restriction. Their sizes are comparable to \(Y\) by the PNT. The first band contains \(O(U/\log Q)\) primes by Brun–Titchmarsh. Including parent weights and pair odds, the contribution per joint bin is \(O(1/(Y^2\log Q))\). At each \(Q\), the reciprocal squares sum geometrically to \(O(1/(H(\log H)^2))\). Since \(q<p\le P\) and \(q\gg H^{1/4}\) here, summing over \(Q\) gives \(O(h/(\log H)^2)\). This proves (1).

Under the derivative hypothesis each entire half-window has mass \(Lh+o(h)\). If the paired construction's neighboring-prime hits were to carry a fixed positive fraction along shrinking windows, some fixed \(\epsilon>0\) would therefore be required with a positive fraction of those hits at \(y<H^{1/2-\epsilon}\). Such hits require a prime at distance \(O(y^2/H)=O(H^{-2\epsilon})\) from the reciprocal curve. The argument does not rule them out, and it places no restriction on patterns outside this two-prime family. The first-derivative existence question remains open.
