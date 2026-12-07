# Independent review of a uniform lower bound for totient-ratio intervals

Let \(s>0\) and take independent prime marks with odds \(s/(p-1)\). Write \(\mu_s\) for the law of \(\prod_p(1-1/p)^{B_p}\). Fix a compact \(K\subset(0,1)\) and a bounded interval \(I\) with nonempty interior. If \(17/30<\theta_0<\theta_1<1\) and \(A\ge0\) satisfy

\[
s\int_{\theta_0}^{\theta_1}(2-v)^A\,dv>1,
\]

then, uniformly for \(x\in K\) and sufficiently small \(h>0\),

\[
\mu_s(x+hI)\gg_{K,I,s,\theta_0,\theta_1,A}
             \frac{h}{(\log(1/h))^{s+1+A}}.
\tag{1}
\]

For \(s=1\), the choices \(A=4,\ \theta_0=567/1000,\ \theta_1=995/1000\) give an integral of \(1.0034895225\ldots\). The ordinary-law exponent in (1) can thus be taken to be 6. For each fixed \(s>0\), sufficiently large \(A\) gives a finite exponent.

Choose \(t\) as the midpoint of a fixed positive-length subinterval of \(x+hI\), and choose \(\eta\asymp_I h\) with \([t-2\eta,t+2\eta]\subset x+hI\). For small \(h\) all these \(t\) belong to \([\alpha,\beta]\subset(0,1)\). Put \(L=\log(1/\eta)\). The cutoff for the random product will be \(P=\eta^{-3}\).

Start a deterministic product at 1 and introduce increasing primes starting above a fixed large \(Q\). Stop immediately before the first multiplication which would send the product to or below \(t\). Since the product over consecutive primes tends to zero, the seed uses primes below a finite bound uniform in \(t\ge\alpha\). Write \(r\) for the seed value, \(g=r-t>0\), and \(q=r/g\). The crossing prime is at most \(q\), so \(q>Q\) and every seed prime is below \(q\). The product of the insertion odds of the seed primes has a uniform positive lower bound. The seed gap can be arbitrarily small.

At a current node, write \(U=\log(1/g)=\log q-\log r\). Its child obtained with \(p=q+u\) has gap \(g'=gu/(q+u)\). For \(q^{\theta_0}\le u\le q^{\theta_1}\) we have

\[
 g'\ge \tfrac12 g^{2-\theta_0},\qquad
 g'\ll_\alpha g^{2-\theta_1},\qquad
 \frac{\log(1/g')}{U}=2-\frac{\log u}{\log q}+O_\alpha(1/\log q).
\]

The first bound uses \(r^{\theta_0-1}\ge1\) and \(p\le2q\). For large \(Q\) the next inverse parameter \(q'=q(p-1)/(p-q)\) is greater than \(p\). This gives increasing prime paths. At a node with \(g>\eta\), all primes used in expansion or in the terminal strip below are at most \(2/\eta<P\).

When \(\eta<g^{2-\theta_0}/2\), expand using the entire range of \(u\) above. Put \(v=\log u/\log q\). The limiting weighted sum is

\[
\sum_{q^{\theta_0}\le p-q\le q^{\theta_1}}
\frac{s}{p-1}\frac{g}{g'}
\left(\frac{\log(1/g')}{U}\right)^A
=s\int_{\theta_0}^{\theta_1}(2-v)^A\,dv+o(1).
\tag{2}
\]

Indeed \(g/g'=p/u\). The prime number theorem in short intervals gives \(\pi(q+y)-\pi(q)=(1+o(1))y/\log q\) uniformly in this range. Apply partial summation to \(u^{-1}(2-\log u/\log q)^A\). Its derivative is \(O_A(u^{-2})\), so the uniform relative error in the prime count contributes \(o(1)\). Endpoint terms are \(O_A(1/\log q)\). The sum with weight \(1/u\) stays bounded, which also permits the uniform \(O_\alpha(1/\log q)\) replacement of the log-gap ratio. Guth and Maynard's Corollary 1.3 states the result through \(y\le q^{0.99}\). For \(q^{0.99}\le y\le Cq\) split the interval into \(\lceil y/q^{0.98}\rceil\) equal pieces. Each has length comparable to \(q^{0.98}\) and base comparable to \(q\); uniform relative error sums to uniform relative error. This extension matters since cutting the upper exponent at 0.99 gives an integral below 1 even at lower endpoint \(17/30\) when \(s=1,A=4\).

Choose \(Q\) so the multiplier (2) exceeds 1 at every expansion. All children of an expansion satisfy \(g'>\eta\). Increasing \(Q\) also ensures \(U'\ge(1+\delta)U\) for some fixed \(\delta>0\) since \(\theta_1<1\). The tree therefore has finite depth \(O_{\theta_1}(\log L)\).

For \(\eta<g\) and \(\eta\ge g^{2-\theta_0}/2\), select all primes with residual in \([\eta/8,\eta/4]\). Their real interval is

\[
\left[\frac{q}{1-\eta/(8g)},\frac{q}{1-\eta/(4g)}\right].
\]

Its length is comparable to \(q\eta/g\gg_\alpha q^{\theta_0}\), and both endpoints are between \(q\) and \(4q/3\). The same short-interval count, with a fixed margin below \(\theta_0\), gives total insertion odds \(\gg_s\eta/(g\log q)\). This is \(\gg_s\eta U^A/(g L^{A+1})\), since \(g>\eta\) implies \(U<L\) and \(q\le 1/g\). A seed with \(g\le\eta\) already lies in the desired inner interval.

Let the mass below a node mean the sum of products of odds from that node through its terminal descendants, excluding the node's existing factors. Backward induction using (2) now bounds this mass below by \(c_s\eta U^A/(gL^{A+1})\) at every node with \(g>\eta\). At the seed this is \(\gg\eta/L^{A+1}\). The immediate-stop seed contributes relative weight 1. Every terminal pattern has a unique path, since the primes increase and the stopping decision is determined by the prefix. Prescribing exactly one such pattern through \(P\) gives its odds multiplied by the shared empty-pattern probability \(\prod_{p\le P}(1+s/(p-1))^{-1}\asymp_s(\log P)^{-s}\) by Mertens' theorem. The terminal prefix lies in \([t,t+\eta]\). The independent tail has expected additive ratio loss bounded by \(\sum_{p>P}\Pr(B_p=1)/p=O_s(1/P)\). With probability \(1-O_s(\eta^2)\) its loss is at most \(\eta\). This proves (1) for every endpoint convention.

As a consequence, every interior point of finite upper symmetric density for \(\mu_s\) has symmetric local dimension exactly 1. For a symmetric interval of radius \(h\), the upper mass bound is \(O(h)\) and (1) gives the complementary logarithmic bound. The same reasoning applies to either half-window with finite upper one-sided density. The estimate allows a finite strictly positive ordinary derivative for \(\mu_1\).

Vincent Toulmonde, “Sur les variations de la fonction de répartition de \(\varphi(n)/n\),” *Journal of Number Theory* **120** (2006), no. 1, 1–12, DOI [10.1016/j.jnt.2005.10.015](https://doi.org/10.1016/j.jnt.2005.10.015), is directly relevant. The abstract describes a power-of-\(\varepsilon\) lower bound for \(G(t+\varepsilon t)-G(t)\). The abstract does not specify its exponent or the boundary factors in the full theorem. A comparison claiming priority or a specific numerical improvement would require its precise theorem. The prime-count input is Larry Guth and James Maynard, “New large value estimates for Dirichlet polynomials,” Corollary 1.3, [arXiv:2405.20552](https://arxiv.org/abs/2405.20552).
