# Every large prefix of the logarithmic Bernoulli model needs a positive fraction of edits

Let the indicators $X_a$ of $A\subseteq\mathbb N_0$ be independent with probabilities $p_a=\min(1,d\sqrt{\log(a+2)/(a+1)})$, where $d>0$ and $c=\pi d^2$. Finite changes in this formula have no effect on the proof. Almost surely there is a deterministic constant $\delta=\delta(c)>0$ such that for **every** $B$ with ordered representation function $r_B(n)/\log(n+1)\to c$, all sufficiently large integers $T$ satisfy
$$
 |(A\setminus B)\cap[0,T]|\geq\delta\sqrt{T\log T},
 \qquad |(B\setminus A)\cap[0,T]|\geq\delta\sqrt{T\log T}.
$$
The point from which the inequalities hold can depend on the realization and on $B$. The event of probability one and $\delta$ are common to all $B$. The result is conditional on a matching-coefficient root $B$ existing.

## One scale and four local probabilities

Take $N=2^j$, $\ell=\log N$, and $J=\lceil N^{1/10}\rceil$. Use vertices $V=[J,2N]\cap\mathbb N_0$. For $N\leq n\leq 2N$ let $W_n$ count unordered **distinct** pairs from $A\cap V$ with sum $n$. Set
$$
 P=\max_{a\in V}p_a=O(N^{-1/20}\sqrt\ell),\quad
 S=\sum_{a\in V}p_a\asymp\sqrt{N\ell},\quad
 \lambda_n=\mathbb E W_n=(c/2)\ell+O(1).
$$
These estimates are uniform. For the last one, put $m=n+2$, $i=a+1$ and $L=\log m$. Subtract $L$ from $\sqrt{\log(i+1)\log(m-i+1)}$. The absolute difference is at most $\log(m/i)+\log(m/(m-i))$, since the two logarithms in the square root lie between zero and $L$ and $\sqrt{uv}\geq\min(u,v)\geq u+v-L$. Its sum against $[i(m-i)]^{-1/2}$ is $O(1)$ by monotone integral comparison on the two halves, using integrability of $t^{-1/2}(1+|\log t|)$ on $(0,1)$. The sum of the weights is $\pi+O(m^{-1/2})$ by the decreasing/increasing Riemann comparisons for the arcsine integral. Trimming each endpoint costs $O(\ell\sqrt{J/N})=o(1)$, the diagonal costs $O(\ell/N)$, and clipping finitely many $p_a$ contributes $o(1)$. Divide by two for unordered pairs.

Choose a fixed $u>1$ so close to $1$ that $I=(c/2)(u\log u-u+1)<1/200$. Set $k=\lfloor(uc/2)\ell\rfloor$ and $h=N^{-I}/\sqrt\ell$. With $q(\lambda,t)=e^{-\lambda}\lambda^t/t!$, Stirling's formula gives
$$
 q(\lambda_n,k+j)\asymp h
$$
for bounded integer $j$ uniformly in $n$ and $N$. Changing $\lambda_n$ by $O(P^2)$ changes these masses by a relative $O(P^2)$, by differentiating $\log q$ with respect to $\lambda$.

We will use the following elementary approximation. For at most four distinct target sums, use any common vertex set obtained by deleting at most six vertices from $V$. The joint probability at any specified integer vector differs from that for independent Poissons with the respective residual means by $O(P\ell)$. To prove this, enumerate the edges of the target matchings, setting $Y_i=X_aX_b$ for edge $i$. Distinct targets give distinct edges, and the union has maximum degree four. Write $\rho_i=\mathbb E Y_i$ and $z_i=e^{it_s}$ for an edge of target $s$. In the characteristic function the factor $H_i=1+(z_i-1)Y_i$ has modulus one. Remove from $\prod_{j<i}H_j$ all edges sharing an endpoint with $i$, leaving a product independent of $Y_i$. The two products differ in absolute value by at most $2\sum_{j<i,\,j\sim i}Y_j$. It follows that
$$
 |\operatorname{Cov}(Y_i,\prod_{j<i}H_j)|
 \leq 2\sum_{j<i,\,j\sim i}(\mathbb E[Y_iY_j]+\rho_i\rho_j).
$$
Here covariance denotes $\mathbb E[UV]-\mathbb E U\,\mathbb EV$, without conjugation. Telescope the expectations of the initial products against the product of the individual expectations. Each step costs at most twice the right side above. Every edge has at most six neighbors, $\mathbb E[Y_iY_j]\leq P\rho_i$ for incident distinct edges, and $\sum_i\rho_i=O(\ell)$. Thus the first error is $O(P\ell)$. Replacing each $1+(z_i-1)\rho_i$ by $\exp((z_i-1)\rho_i)$ costs $O(\sum_i\rho_i^2)=O(P^2\ell)$ because both types of factors have modulus at most one. Fourier inversion of the resulting torus bound gives the asserted additive error. No path or acyclicity assumption is used here.

In particular, if some vertices are prescribed occupied, their joint occupation probability will be restored separately as a weight. Conditional on those occupations, delete the forced vertices. In each target the remaining mean has changed by $O(P^2)$, because each of at most six vertices lies on at most one edge of that target. An edge with exactly one forced endpoint activates with conditional probability at most $P$; there are at most 24 such edges across four targets. Except on an event of conditional probability $O(P)$, each count equals the residual count plus the number of its edges with both endpoints forced. This proves an additive $O(P\ell)$ shifted-Poisson formula for every prescribed pattern of at most six forced vertices. Replacing residual means by original means at the bounded shifts used below changes the product by $O(P^2)$, which the same bound absorbs.

## High targets and the second moment of their vertex degrees

Set $\mathcal T=\{N\leq n\leq2N:W_n=k\}$. Uniformly $|\mathcal T|\asymp Nh$ almost surely at all sufficiently late dyadic scales. Indeed its expectation is comparable to $Nh$ by the one-target formula, and
$$
 \operatorname{Var}|\mathcal T|\ll Nh+N^2P\ell
$$
by the two-target formula and the corresponding product of the one-target formulas. Relative to $N^2h^2$ the right side decays by a power of $N$. Chebyshev's inequality and Borel–Cantelli give the assertion.

For $a\in V$ define $D_a$ as the number of $b\in V$ with $b\ne a$, $X_b=1$, and $a+b\in\mathcal T$. Then
$$
 \sum_a X_a D_a^2=2k|\mathcal T|+Z,\qquad
 Z=\sum_{(a,b,d)} X_aX_bX_d\,\mathbf1_{\{W_{a+b}=W_{a+d}=k\}}.
$$
The latter sum uses ordered distinct triples in $V$ with both sums in $[N,2N]$. The diagonal term counts two endpoints of each of the $k$ edges at every high target. Within a triple the two targets differ because $b\ne d$. Among these three forced vertices each target has precisely its designated edge: $b+d=a+b$ would give $a=d$, and $b+d=a+d$ would give $a=b$. Therefore, conditional on the triple being occupied, its two-event probability is
$$
 q(\lambda_{a+b},k-1)\,q(\lambda_{a+d},k-1)+O(P\ell).
$$
Since $P\ell=o(h^2)$ and the sum of all triple occupation weights is at most $S^3$, this gives $\mathbb E Z\ll S^3h^2$.

For $\operatorname{Var} Z$, expand over ordered pairs of triples. Call the pair generic if all six vertices are distinct, the four targets are distinct, and none of the other unordered pairs of those vertices realizes any one of the four targets. On a generic pair, conditioning on all six occupations forces exactly one edge at each target. Its conditional four-event probability is the product of the four masses $q(\lambda_n,k-1)$ plus $O(P\ell)$. The corresponding product of the two individual conditional probabilities has the same main term and the same additive error. Because six distinct vertex occupations are independent, the covariance of the two summands is bounded in absolute value by $O(P\ell)$ times the product of their six $p$-weights. Generic covariances thus sum to $O(S^6P\ell)$.

For nongeneric pairs, bound each covariance in absolute value by twice the probability of all distinct vertices being occupied. With a repeated vertex, partition the six positions by equality into at most five classes; the sum of the resulting weights is at most $S^5$ per pattern, since $S\geq1$. With six distinct vertices, an equal pair of target sums or an extra forced pair is a nontrivial equality between two sums in the six coordinates. The designated pair itself was excluded from the extra-pair condition. After cancellation at least one variable has nonzero coefficient and is determined by the other five. Its probability is at most one, so the total weight is at most $S^5$ for that pattern. There are only finitely many patterns independent of $N$. We obtain
$$
 \operatorname{Var}Z\ll S^6P\ell+S^5,\qquad
 \frac{\operatorname{Var}Z}{S^6h^4}
 \ll (P\ell+S^{-1})h^{-4}=O(N^{-1/50}).
$$
Indeed $4I<1/50$, while $P\ell\ll N^{-1/20}\ell^{3/2}$ and $h^{-4}=N^{4I}\ell^2$. Chebyshev and Borel–Cantelli now give $Z\ll S^3h^2$ almost surely on **every** sufficiently late dyadic scale, with a deterministic implied constant. Also $2k|\mathcal T|\ll S^2h\ll S^3h^2$, since $Sh\to\infty$.

## Cost of repairing the high targets

On this event, fix any $B$ with the stated root asymptotic. Uniformly for $N\leq n\leq2N$, its ordered count is at most $(c+o(1))\ell$. For each $n\in\mathcal T$, the original trimmed count alone contributes $2k=(uc+o(1))\ell$ ordered representations. At least a fixed positive multiple of $\ell$ of its unordered edges must have an endpoint outside $B$, since the edges with both endpoints in $B$ produce two ordered representations each. Consequently
$$
 \sum_{a\in (A\setminus B)\cap V} D_a\gg \ell Nh .
$$
By Cauchy–Schwarz and the degree bound,
$$
 |(A\setminus B)\cap[0,2N]|
 \gg \frac{(\ell Nh)^2}{S^3h^2}\asymp\sqrt{N\ell}.
$$
This holds on all late dyadic scales with constants independent of $B$. Monotonicity gives the corresponding lower bound for every sufficiently large integer $T$.

Finally $|A\cap[0,T]|\sim 2d\sqrt{T\log T}$ almost surely, by summing its probabilities and applying the independent Bernoulli Chernoff bound, whose tails for fixed relative error are summable even over all integers $T$. A matching-coefficient root $B$ also satisfies $|B\cap[0,T]|\sim 2\sqrt{c/\pi}\sqrt{T\log T}$. Indeed $F_B(e^{-s/T})^2=\sum_n r_B(n)e^{-sn/T}\sim cT\log T/s$ for each fixed $s>0$. The rescaled counting measures $\nu_T=(T\log T)^{-1/2}\sum_{b\in B}\delta_{b/T}$ thus have Laplace transforms tending to $\sqrt{c/s}$, the transform of $\sqrt{c/\pi}\,x^{-1/2}\,dx$. To justify passage to $[0,1]$, weight by $e^{-x}$ to obtain finite measures. Their tails past $M$ are uniformly $O(e^{-M/2})$ by the transform bound at $s=1/2$. Every subsequential weak limit has the specified Laplace transforms, which determine it (polynomials in $e^{-x}$ are dense after mapping to $[0,1]$). The limit has no atom at $1$. Integrating $e^x$ on $[0,1]$ for these weighted measures yields the claimed counting asymptotic. Since $d=\sqrt{c/\pi}$, the prefix counts of $A$ and $B$ differ by $o(\sqrt{T\log T})$. Thus additions equal removals up to this lower-order error. Reducing the positive constant if necessary proves both inequalities.

For a root $B$ with limiting coefficient $c_B>0$ that may differ from $c$, a positive lower bound on the symmetric-difference size holds uniformly in $c_B$. If $c_B\leq c(1+u)/2$, the excess $2k-r_B(n)$ on high targets is at least a fixed positive multiple of $\ell$, independent of $c_B$, for all sufficiently large $N$. The deletion argument applies verbatim. If $c_B>c(1+u)/2$, the limiting summand constant $2\sqrt{c_B/\pi}$ exceeds $2\sqrt{c/\pi}$ by at least $2\sqrt{c/\pi}(\sqrt{(1+u)/2}-1)>0$, so at least a fixed positive multiple of $\sqrt{T\log T}$ additions are necessary. In particular, on this same event there exists $\varepsilon(c)>0$ such that every logarithmic root $B$, of any coefficient, has
$$
 \liminf_{T\to\infty}\frac{|(A\mathbin{\triangle}B)\cap[0,T]|}{\sqrt{T\log T}}\geq\varepsilon(c).
$$
