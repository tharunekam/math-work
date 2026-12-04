# A local two-prime sieve at and just below the critical cutoff

Let \(0<x<1\) be fixed, and assume only \(\mathbb P(|X-x|\le t)\ll_x t\) at sufficiently small \(t\). Let \(B_p\) be the independent prime bits of the Euler product. Fix \(0<\epsilon<1/2\) and \(H_0>0\). Uniformly for \(P^{1/2+\epsilon}\le T\le P\), \(0<hP^2\le H_0\), and sufficiently large \(P\), there is \(c=c(\epsilon)>0\) such that
\[
\mathbb E\left[{\bf1}_{|X-x|\le h}
 \sum_{T<p\le 2T}\sum_{\substack{P<q\le2P\\q\ne p}}B_p B_q\right]
 \ll_{x,\epsilon,H_0} \frac{h}{\log^2 P}+P^{-2-c}. \tag{1}
\]
The sums are over primes. In particular for fixed \(\eta>0\) and \(h=\eta/P^2\), the joint probability of \(|X-x|\le h\), a mark in \((P,2P]\) and a distinct mark in \([P^{1/2+\epsilon},P]\) is \(O_{x,\epsilon,\eta}(h/\log P)\), summing over \(O(\log P)\) blocks (enlarge blocks at the lower endpoint, or use \(\epsilon/2\)). This holds for rational and irrational centres and includes the full remaining Euler tail.

## Counting integer pairs near the two-prime defect curve

Fix a possible value \(v\in(0,1]\) before inserting both primes. We bound
\[
\#\{p\in(T,2T],\ q\in(P,2P]:p,q\text{ prime}, |v(1-1/p)(1-1/q)-x|\le h\}
 \ll_{x,\epsilon,H_0}L\left(\frac{hP^2}{\log^2P}+P^{-c}\right),
 \quad L=T^2/P. \tag{2}
\]
An eligible pair implies \(v-x\asymp_x 1/T\) since \(h=O(P^{-2})\). Put \(A=v/(v-x)\asymp_x T\). For each eligible first argument \(s=p\), write \(y=v(1-1/s)\). Eligibility gives \(y-x=y/q+O(h)\asymp_x P^{-1}\). The exact real solution of \(y(1-1/f)=x\) is
\[
 f(s)=\frac{y}{y-x}=A+\frac{A(A-1)}{s-A}.
\]
Consequently \(|q-f(s)|\le C_x hP^2=:H\), since \(|q-f|=q|y(1-1/q)-x|/(y-x)\). Also \(s-A=s(y-x)/(v-x)\asymp_x T^2/P=L\). Enlarge the candidate first arguments to \(s\in I=[A+c_xL,A+C_xL]\), with fixed positive constants large enough in the upper bound and small enough in the lower bound. Then \(|I|\asymp_x L\) and for each fixed \(k\ge1\),
\[
 |f^{(k)}(s)|\asymp_{x,k} P/L^k\qquad(s\in I).
\]

For rational \(v=u/D\) in lowest terms, \(x=a/b\), and \(k_0=bu-aD\), this is precisely the real curve underlying the integer identity
\[
(k_0 p-bu)(k_0 q-bu)=aD\,bu+k_0 K,\qquad
 K=bu(p-1)(q-1)-aDpq.
\]
The permitted window is \(|K|\le bhDpq\). Factoring the right side for each \(K\) alone permits \(O(1+hDP^2)\) possible integers when \(T\le P\), with \(O(1+hDTP)\) the sharper bound. For large \(D\) this does not control the thin-curve count. Estimate (2) counts all admissible defects at once, uniformly in \(D\). Algorithm A of Erdős, Luca and Pomerance supplies uniqueness of a squarefree prefix with a specified reduced ratio. No assertion that its prime factors have a mark in the required range is needed or implied. [Primary source, Lemma 1 and Algorithm A](https://math.dartmouth.edu/~carlp/PDF/gcdnphin14.pdf).

### Simultaneous congruences in the strip

Let \(A_{d,e}\) count integer pairs \(s\in I\), \(|q-f(s)|\le H\), with \(d\mid s\), \(e\mid q\), without a primality restriction. There exist \(\delta,c_0>0\) depending only on \(\epsilon\) such that, for \(d,e\le P^\delta\),
\[
 A_{d,e}=\frac{2H|I|}{de}+O_{x,\epsilon,H_0}(L P^{-c_0}). \tag{3}
\]
This is uniform even when \(H\) tends to zero. For \(s=dn\), the number of multiples of \(e\) in the vertical interval of radius \(H\) is the count of integers in an interval of length \(2H/e\) centered at \(f(dn)/e\). Its average over centres modulo one is \(2H/e\); its discrepancy from that average is bounded by the interval discrepancy of the points \(f(dn)/e\), allowing single endpoints. The harmless integer-rounding error in the mean is \(O_{H_0,x}(1)\).

Here are explicit parameter choices sufficient for a power saving. Take \(0<\delta<\epsilon/4\), let \(N\asymp L/d\) denote the length in \(n\), and take an integer \(k>3/\epsilon+3\). For harmonics \(1\le j\le P^\delta\), the absolute \(k\)-th derivative of \(j f(dn)/e\) is within fixed factors of \(\lambda=(jP/e)N^{-k}\) with constant sign. Now \(N\gg_x P^{2\epsilon-\delta}\), \(N\ll_x P\), \(P^{1-\delta}\le jP/e\le P^{1+\delta}\). Thus \(\lambda\ll P^{-1}\), and \(N^k\lambda\ge P^{1-\delta}\). The three terms in Heath-Brown's Theorem 1 after division by \(N^{1+\tau}\) are
\[
 \lambda^{1/[k(k-1)]},\quad N^{-1/[k(k-1)]},\quad
 (N^k\lambda)^{-2/[k^2(k-1)]}.
\]
All are negative fixed powers of \(P\). Taking \(\tau>0\) sufficiently small gives a uniform exponential-sum bound \(O(N P^{-c_1})\) for all these harmonics. The Erdős–Turán inequality with truncation \(\lfloor P^\delta\rfloor\) gives (3) after decreasing \(c_0\). Negative derivative is handled by complex conjugation and the initial interval is translated to start at zero. [Primary source, Theorem 1](https://arxiv.org/pdf/1601.04493).

### Two upper-bound sieves

Choose \(z=P^\theta\) with positive \(\theta\) so small that \(2\theta<\delta\) and \(8\theta<c_0/2\). We record the elementary upper weights to make the log savings and error costs explicit. Let
\[
 G=\sum_{r\le z}\frac{\mu(r)^2}{\varphi(r)}\gg\log z,
 \quad y_r=\frac{\mu(r)}{\varphi(r)G},\qquad
 \lambda_d=d\sum_{d\mid r,\ r\le z}\mu(r/d)y_r.
\]
Here \(G\gg\log z\) follows already from the positive density of squarefree integers and partial summation. These real weights have \(\lambda_1=1\), \(\lambda_d=0\) unless squarefree \(d\le z\), and \(|\lambda_d|\le d\le z\). Möbius inversion gives \(\sum_{r\mid d}\lambda_d/d=y_r\) for \(r\le z\), and hence
\[
 \sum_{d,f\le z}\frac{\lambda_d\lambda_f}{[d,f]}
 =\sum_{r\le z}\varphi(r)y_r^2=1/G.
\]
Square \(\sum_{d\mid s}\lambda_d\) and the analogous expression for \(q\), and multiply. This nonnegative product is one whenever both coordinates are primes exceeding \(z\). Summing it over the integer strip majorizes the number of eligible prime pairs. On expansion apply (3) with divisors \([d,f]\), \([e,g]\le z^2\). The main term is \(2H|I|/G^2\), and the sum of absolute errors is \(O(L P^{-c_0} z^8)\). This proves (2).

## Summing over the actual independent prime law

The exact deletion identity for distinct \(p,q\) rewrites the joint hit and both marks as
\[
 \frac1{(p-1)(q-1)}\,\mathbb E\big[(1-B_p)(1-B_q)
 {\bf1}_{|X(1-1/p)(1-1/q)-x|\le h}\big].
\]
Drop the two absence indicators and sum at the common value \(v=X\). If a pair is eligible, \(|v-x|\ll_x 1/T\). Finite upper density bounds this precursor mass by \(O_x(1/T)\). Apply (2) and the odds bound \(O((TP)^{-1})\) to get (1), because \(L/(T^2P)=P^{-2}\). Every other prime, including all remaining large primes, was retained throughout the expectation.

For a fixed smaller-than-critical shell satisfying \(P^{-c/2}\le hP^2\le H_0\), the error term in (1) is \(o(h/\log^2 P)\). It follows that the same summation over all indicated earlier primes gives \(O(h/\log P)\) there. The implicit constants and \(c\) depend on the fixed lower exponent gap \(\epsilon\); this proof does not extend to arbitrary smaller \(P\) or to \(T\le\sqrt P\), where the first-coordinate interval can contain only boundedly many integers. Summing also over \(O(\log P)\) different critical-prime shells loses a further logarithm. Patterns with no critical mark or no qualifying earlier mark are outside (1), regardless of their reduced denominator. The full rational-centre problem remains open.
