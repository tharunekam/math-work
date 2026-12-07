# Strict-right isolation of a totient ratio and domination of the full terminal sum

Fix a compact subinterval of $0<x<1$. Write $R_k=\phi(k)/k$, $T_k=1/(R_k-x)$ for $R_k>x$, and use the registered squarefree labels $P^+(k)\le T_k$ and the closed upper horizon $T_k\le X$. The genuine weights are $V_j(k)=T_k(\log k/\log T_k)^j/[k(\log T_k)^2]$, with $S_j(X)$ their unrestricted sum above the fixed lower time cutoff. Only the following comparisons are needed on $U<T_k\le2U$, for fixed nonnegative integer $j$ and $U\ge2$:
$$
 V_j(k)\ll {U\over \phi(k)(\log U)^2}
   (1+\log k/\log U)^j,\qquad
 V_j(m)\gg_j {T_m\over m(\log T_m)^{j+2}}\quad(m\ge2).
$$
These follow from the defining logarithmic height factor, $R_k\ge x$ and $\log m\ge\log2$. Bounded times contribute a bounded amount since only finitely many primes may divide the labels. All logarithms below are natural. Put $D(U)=\sqrt{\log U\log\log U}$.

## A strict-right arithmetic estimate

Fix $a>0$, $C>0$, $c>0$, and $j\ge0$. Uniformly in squarefree $m$ with $R_m=r\ge a$ and $m\le(aU/C)^{1/8}$,
$$
 \sum_{\substack{k\ {\rm squarefree},\,P^+(k)\le cU\\
                     r<R_k\le r+C/U}}
 { (1+\log k/\log U)^j\over\phi(k)}
 \ll_{a,C,c,j,\eta}\exp\{-(1/5-\eta)D(U)\}
 \quad(\eta>0).
 \tag{1}
$$
The strict lower endpoint is essential.

The analytic input is V. Toulmonde, *Module de continuité de la fonction de répartition de $\varphi(n)/n$*, Acta Arith. **121** (2006), 367–402, Théorème 1, p. 370, DOI [10.4064/aa121-4-6](https://doi.org/10.4064/aa121-4-6). For $0<\varepsilon<1/3$ and $r=R_n$ for some $n\le\varepsilon^{-1/8}$, his absolute uniform right-hand estimate is
$$
 G(r/(1-\varepsilon))-G(r)
 \ll \exp\{-D(1/\varepsilon)/5\},
$$
where $G$ is Schoenberg's distribution function. Take $\varepsilon=(C/U)/(r+C/U)$. Then $\varepsilon^{-1}=1+rU/C$, and $D(1/\varepsilon)=D(U)+o(1)$ uniformly for $a\le r\le1$. This uses the printed exponent $1/5$.

Let $(B_p)_p$ be independent Bernoulli variables of means $1/p$; the product $R=\prod_p(1-1/p)^{B_p}$ has law $dG$. This follows by finite-dimensional divisibility densities and the vanishing mean tail $\sum_{p>z}(-\log(1-1/p))/p$. For $H=\log U$, set $K=\exp(H^2)$, $Z=\exp(2H^2)$. For squarefree $k$ with $P^+(k)\le cU$, the event that the selected primes through $Z$ are exactly the divisors of $k$ has probability $M(Z)/\phi(k)$, with $M(Z)=\prod_{p\le Z}(1-1/p)\asymp1/\log Z$. These cylinders are disjoint. If $k\le K$ and $R_k>r$, the exact rational gap is at least $1/(km)$. The conditional mean of the independent tail loss $1-\prod_{p>Z}(1-1/p)^{B_p}$ is at most $\sum_{p>Z}p^{-2}\ll1/Z$. Thus with probability at least $1/2$ (uniformly for large $U$) the tail loss is below $1/(2km)$. On these cylinders $R$ is strictly above $r$ and at most $r+C/U$. It follows that the contribution to (1) from $k\le K$ is
$$
 \ll_j (1+H)^j H^2\exp\{-D(1/\varepsilon)/5\}.
$$

For completeness, for fixed $b>0$,
$$
 \sum_{P^+(k)\le cU}^{\rm sf}{e^{b\log k/H}\over\phi(k)}
 =\prod_{p\le cU}\left(1+{p^{b/H}\over p-1}\right)\ll_{b,c}H.
$$
Divide the Euler product by $\prod(1+1/(p-1))$ and take logarithms. The logarithm of the quotient is at most $\sum_{p\le cU}(p^{b/H}-1)/p\ll_b H^{-1}\sum_{p\le cU}\log p/p=O_{b,c}(1)$. For $k>K$ put $v=\log k/H>H$. Since $(1+v)^j\ll_j e^v$, its total contribution is $O_j(e^{-H}H)$ using $b=2$. This proves (1) with arbitrary fixed polynomial height moments.

## The inclusive horizon

For any $\kappa<1/5$, as $T=T_m\to\infty$, uniformly in squarefree $m\ge2$ and centres in the specified compact interval,
$$
 \log m\le\kappa D(T)
 \quad\Longrightarrow\quad
 S_j(T)=V_j(m)(1+o(1)).
 \tag{2}
$$
In particular $P^+(m)\le m<T$ for all sufficiently large $T$. The map $k\mapsto R_k$ on squarefree labels is injective: the largest prime $p\mid k$ survives in the reduced denominator since $p\nmid\prod_{q\mid k}(q-1)$; peel off $p$ and induct, with $R_1=1$.

For $T_k\le T_m$ one has $R_k\ge r$. Equality gives $k=m$. If additionally $U<T_k\le2U$ then $R_k-r\le 1/U$. Choose $\theta<1$ and $\eta>0$ with $(1/5-\eta)\sqrt\theta>\kappa$. Partition into dyads downward from $T$. The blocks with $U\ge T^\theta$ satisfy the height bound on $m$ in (1); applying (1) with $C=1$, $c=2$ and summing geometrically bounds their contribution excluding $m$ by
$$
 O\left(T\exp\{-(1/5-\eta)D(T^\theta)\}\right).
$$
For blocks with $U<T^\theta$, the unrestricted Euler product moment gives the cruder $O_j(1+T^\theta\log(2T))$ in total. Both bounds are $o(T/[m(\log T)^{j+2}])$ under the stated condition, uniformly. This proves (2). The maximum-time label is included; changing the endpoint convention can remove precisely that label.

## Dense examples with bounded odd totient divisor sum

Every open interval in $(0,1)$ contains continuum many irrational $x$ and an increasing chain $m_i$ of true eligible squarefree labels, with last prime $p_i$, for which simultaneously
$$
 \sup_i\sigma_{-1}(\operatorname{odd}\phi(m_i))<\infty,\qquad
 0<w_i:=p_i-Q_{m_{i-1}}<p_i^{-i},\qquad
 S_j(T_{m_i})=(1+o(1))V_j(m_i)\longrightarrow\infty
 \tag{3}
$$
for every fixed $j\ge0$ (ignoring an initial finite segment). Here $Q_k=R_k/(R_k-x)$ is the genuine one-prime threshold at the final centre. The shifted-prime factors can have arbitrarily small additional odd Euler factor after the seed.

Here is the prime selection used in the construction. For each fixed $M\ge3$ let $d$ be the product of odd primes at most $M$. In each $[Y,2Y]$ for all sufficiently large $Y$ depending on $M$ there exists a prime $p\equiv-1\bmod d$ satisfying
$$
 \sum_{\substack{\ell\mid p-1\\\ell>M,\ \ell\ {\rm prime}}}1/\ell
 \ll 1/(M\log M) ,
 \tag{4}
$$
with an absolute implied constant. The other sieve inputs are the prime number theorem in fixed progressions and the interval Brun–Titchmarsh inequality (H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134). The prime number theorem in this fixed progression supplies $\gg Y/(\phi(d)\log Y)$ candidates. For $M<\ell\le Y^{1/4}$ the joint congruences specify one reduced class modulo $d\ell$. The interval Brun–Titchmarsh inequality, with $Y$ large enough that $d\le Y^{1/4}$, gives $\ll Y/(\phi(d)(\ell-1)\log Y)$ candidates in that class. Sum with weight $1/\ell$, using $\sum_{\ell>M}1/(\ell(\ell-1))\ll1/(M\log M)$ by Chebyshev's bound. Each $p-1\le2Y$ has at most five prime factors exceeding $Y^{1/4}$ and their reciprocal sum is at most $5Y^{-1/4}$. Division by the candidate count proves (4). The same argument applies to any fixed positive-length proportional subinterval. The input $M$ is fixed before choosing $Y$ at each stage.

Start with a squarefree seed $m_0$ such that $r_0=R_{m_0}$ lies inside the given interval. These ratios are dense by greedily multiplying decreasing Euler factors while retaining a prescribed lower bound, or by the divergence of the prime harmonic series with summands tending to zero. At each level take $m_i=m_{i-1}p_i$ with $p_i$ arbitrarily large: first fix increasing $M_i$ exceeding the odd prime factors of $\phi(m_0)$ with $\sum_i 1/(M_i\log M_i)$ as small as desired, then use (4). Subsequent Euler factors can be kept within the interval by geometric growth. All odd prime divisors newly introduced at stage $i$ exceed $M_i$. The reciprocal sum of the union of all these prime divisors is bounded by the sum of the right sides of (4). Irrespective of multiplicities, $\prod_{\ell}(1-\ell^{-1})^{-1}$ over this union is bounded by its exponential harmonic-sum bound. The odd part from the seed is coprime to all new contributions. This proves the first assertion in (3).

The prime sizes can also ensure $p_{i+1}\ge \exp((i+\log(2m_i))^3)$ and $p_{i+1}\ge p_i^{i+5}$. Set $x=\lim R_{m_i}>0$. The tail product gives
$$
 R_{m_i}-x=(1+o(1))R_{m_i}/p_{i+1},\qquad
 T_{m_i}\sim p_{i+1}/x,\qquad T_{m_{i-1}}\sim p_i/x .
$$
Exactly $w_i=T_{m_{i-1}}p_i/T_{m_i}$, so the indicated depth holds. The choice of sizes gives $\log m_i=o(D(T_{m_i}))$, and $T_{m_i}/[m_i(\log T_{m_i})^{j+2}]\to\infty$. This proves the last assertion by (2). If $x$ were rational with fixed denominator $b$, the positive gap from $R_{m_i}$ would be at least $1/(b m_i)$, contradicting this construction. To obtain continuum many distinct limits, branch at every level, using e.g. $p\in[Y,2Y]$ and $p'\in[4Y,8Y]$ chosen by (4); after branching, make each remaining reciprocal tail smaller than one quarter of the gap between the two new ratios. Nested disjoint intervals now distinguish the infinite binary paths.

These examples have infinite upper density for the original Schoenberg law. At $T=T_{m_i}$ condition the primes through $2T$ to give exactly the support of $m_i$. Its probability is $\asymp1/(\phi(m_i)\log T)$. The independent tail loss is at most $1/(2T)$ with probability $1-o(1)$ by $\sum_{p>2T}p^{-2}\ll1/(T\log T)$. Then $R$ lies in $(x,x+1/T]$. Dividing the resulting mass by $1/T$ gives a quantity tending to infinity. Thus (3) obstructs an unrestricted normalized upper estimate for deeply aligned terminals with bounded odd Euler factor. Its surviving term is a genuine arithmetic terminal at the original horizon. The question at a finite positive derivative requires the finite-density hypothesis.
