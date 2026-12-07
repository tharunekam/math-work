# Right prime fibres and the contribution of large crossing primes

**Research status, 2026-12-04.** Paper draft pending independent review of these exact bytes. The full registered Erdős problem remains open in this work.

Fix an interior point $0<x<1$ of the ordinary integer totient law. Write $r_n=\varphi(n)/n$, $r_1=1$, and $M(v)=\prod_{p\le v}(1-1/p)$. All parent integers are squarefree. Use $P(1)=1$ and $P(n)=P^+(n)$ otherwise. On the independent Euler space write $X=\prod_p(1-1/p)^{B_p}$, with $\Pr(B_p=1)=1/p$. Let $R_{p-}$ use primes strictly below $p$ and put
$$
 J_p=p\Pr\{x\le R_{p-}<xp/(p-1)\},\qquad
 K_p=p\Pr\{x<R_{p-}<xp/(p-1)\}.
$$
A first crossing at prime $q>P(n)$ from parent $n$ occurs when $r_n(1-1/q)<x\le r_n$. Its overshoot $s=x-r_n(1-1/q)$ receives weight $1/(\varphi(n)(q-1))$. Write $S_{q\in I}(h)$ for the sum of weights with $q\in I$ and $0<s<h$. The total weight in one fibre is $C_q=J_q/(q^2 M(q))$.

**Theorem.** At every interior point, for finite $r\ge0$,
$$
 F'_+(x)=r\quad\Longleftrightarrow\quad K_p\longrightarrow xr
 \qquad (p\text{ prime}).                                             \tag{1}
$$
If $J_p\to xr$, then for every $30/43<a<1$,
$$
 S_{q>h^{-a}}(h)=\{e^\gamma r(1-a)+o(1)\}\,h\log(1/h).                \tag{2}
$$
Conditional on the latter fibre limit with $r=d>0$, the full derivative is $d$ if and only if
$$
 \frac{S_{q\le h^{-a}}(h)}{h\log(1/h)}\longrightarrow e^\gamma a d     \tag{3}
$$
for one such $a$, equivalently for each such $a$. Here the inherited equivalence between total first-crossing mass and the left derivative supplies the last step. At a point with finite one-sided derivatives $l,r$, the inherited two-sided necessity gives the right-fibre limit. By nonnegativity, (2) implies $l\ge (13/43)r$. Equality of finite positive left and right derivatives is still compatible with these conditions.

A prefix equal to $x$ forces $J_p$ to grow at least as fast as a fixed positive multiple of $p/\log p$ for all sufficiently large $p$, from the probability of specifying its bits and keeping others zero through $p-$. Such a prefix cannot contribute to a strictly right-hand final window. At a nonattained point $K_p=J_p$. Thus boundedness of $J_p$ excludes attained points and $J_p\to xr$ suffices for $F'_+(x)=r$.

## Bounded strict fibres give a right upper density bound

Write $D_+(h)=\Pr(x<X\le x+h)/h$ and $U_p=\sum_{v\ge p}B_v/v$, the sum over primes. We have $R_{p-}-X\in[0,U_p]$, and $U_p$ is independent of $R_{p-}$. Its first and second moments are $O(1/(p\log p))$ and $O(1/(p^2\log p))$, by dyadic summation and the elementary prime counting upper bound.

Choose a prime $p\sim x/(4h)$. Under boundedness of $K_p$, prefixes in $(x,x+2h]$ have probability $O_x(h)$. Prefixes at or below $x$ cannot hit $(x,x+h]$. For a prefix in $(x+2^jh,x+2^{j+1}h]$, $j\ge1$, a hit requires $U_p\ge 2^{j-1}h$, with probability $O_x(4^{-j}/\log p)$. The prefix band itself has probability at most $2\Pr(x<X\le x+2^{j+1}h)$, since the independent event $U_p\le h$ has probability at least $1/2$. Summing gives
$$
 D_+(h)\le C_x+\frac{C'_x}{\log(1/h)}\sup_{t\ge2h}D_+(t).
$$
Choose a small scale below which the coefficient is at most $1/2$. Descending in dyadic intervals from this scale gives $D_+(t)=O_x(1)$.

## Coupling strictly to the right of the centre

For $p\asymp T\to\infty$, use a fixed Lipschitz test supported in $[\delta,L]\subset(0,\infty)$. The event $T(R_{p-}-x)\in[\delta,L]$ has probability $O_{\delta,L}(1/T)$ because the independent event $U_p\le\delta/(2T)$ has probability at least $1/2$ and the resulting $X$ lies in the right-hand window of width $L/T$. The expectation of $U_p$ times the prefix indicator is $O(1/(T^2\log T))$. For the corresponding final event use deletion of a marked coordinate $v\ge p$:
$$
 \mathbb E[B_v\mathbf1_{X\in I}]
 =\frac1{v-1}\mathbb E[(1-B_v)\mathbf1_{X(1-1/v)\in I}].
$$
With $I=x+[\delta,L]/T$ this indicator places the $X$ on the right in $(x,x+(L+O(1))/T]$. Multiplying by $1/v$ and summing gives the same $O(1/(T^2\log T))$ bound for the expectation of $U_p$ times the final indicator. Outside both events the tests vanish. Lipschitz continuity proves that the two measures $T\Pr(T(R_{p-}-x)\in\cdot)$ and $T\Pr(T(X-x)\in\cdot)$ differ by $O(1/\log T)$ on each such test. This argument requires only $D_+=O(1)$.

Assume now that $K_p\to xr$. To control the origin in prefix coordinates, take $p/T$ in a fixed compact subinterval of $(0,\infty)$ and sufficiently small fixed $\epsilon>0$. Choose a prime $p'\sim xT/(2\epsilon)>p$. Every prefix in $(x,x+\epsilon/T]$ that continues with no intervening marks then lies in the window for $K_{p'}$. Hence
$$
 T\Pr(x<R_{p-}\le x+\epsilon/T)
 \le \frac{T}{p'}\frac{M(p-)}{M(p'-)}K_{p'},\qquad
 M(p-)=\prod_{v<p}(1-1/v).
$$
For fixed $\epsilon$ the product ratio tends to one. The limsup of the left side is $O(\epsilon)$ with constant independent of small fixed $\epsilon$. The corresponding bound for $X$ follows from $D_+$.

On any subsequence $T\to\infty$ take a vague limit of the scaled final measures restricted to $(0,\infty)$, using the right upper density bound. For any continuity endpoint $t>0$ of the limit, use primes $p\sim xT/t$. The coupling on compact subintervals and the bound at zero identify its mass of $(0,t]$ as $\lim (T/p)K_p=rt$. All subsequential limits are $r\,du$. Approximation at zero gives $F'_+(x)=r$. In particular, for real $Q\to\infty$ and continuous compactly supported tests on $(0,\infty)$,
$$
 QM(Q)\sum_{P(n)\le Q}\frac1{\varphi(n)}\psi(Q(r_n-x))
 \ \longrightarrow\ r\int_0^\infty\psi(y)\,dy.                         \tag{4}
$$
Take the next prime above $Q$ to obtain the formula, using $p\sim Q$. The convergence extends to bounded compactly supported tests whose discontinuity set has Lebesgue measure zero. Strictly positive $y$ near zero have the preceding boundary bound.

## Necessity of the strict fibre limit

Conversely suppose $F'_+(x)=r$. Then $D_+$ is bounded, the final rescaled law on the right converges to $r\,du$, and the preceding coupling away from zero applies. For $p\asymp T$, condition on the bin $u/2<R_{p-}-x\le u$, where $0<u\le\epsilon/T$. Require no marks from $p$ through $D=\max(p,8/u)$, with probability $M(D)/M(p-)$. By the first moment estimate the independent remainder $\sum_{v>D} B_v/v$ is at most $u/4$ with probability at least $1/2$ for large $T$, uniformly in $u$. The two events place $X$ in $(x,x+u]$. Therefore
$$
 \Pr(u/2<R_{p-}-x\le u)\ll_x u\,\frac{\log D}{\log p}.
$$
Sum over $u=2^{-j}\epsilon/T$, $j\ge0$. Since $\sum2^{-j}(1+j)<\infty$, for fixed $\epsilon$ the limsup of $T\Pr(x<R_{p-}\le x+\epsilon/T)$ is $O_x(\epsilon)$ with constant independent of small $\epsilon$. Apply the coupling with $T=p$ to the scaled interval $(0,xp/(p-1))$, discard $(0,\epsilon]$, and then let $\epsilon\downarrow0$. The limiting measure has no atom at the positive endpoint $x$. This gives $K_p\to xr$ and completes (1).

## A dyadic block of terminal primes

Set $Z=1/h$. Uniformly for $Z^a\le Q\le Z/\sqrt{\log Z}$, we claim that
$$
 S_{Q<q\le2Q}(h)=h(e^\gamma r\log2+o(1)).                              \tag{5}
$$
Uniformity means convergence along every sequence of admissible $(Z,Q)$ tending to infinity. Throughout $hQ=o(1)$. A contributing parent has $0<r_n-x\asymp_x1/Q$ because $r_n/q-h<r_n-x<r_n/q$ and $q\asymp Q$. For $v=r_n-x>0$ put $A=r_n/v$. Eligible primes satisfy exactly
$$
 \frac{r_n}{v+h}<q<A,\qquad Q<q\le2Q,\qquad P(n)<q .                    \tag{6}
$$
For $A\asymp Q$ the first interval has length
$$
 H=\frac{hA^2}{r_n+hA}=(1+o(1))\frac{hA^2}{r_n}.
$$
Take $17/30<\theta<2-1/a$, which is possible since $a>30/43$. Uniformly, $H\gg_x hQ^2\gg Q^\theta$ and $H=o(Q)$. By the uniform prime number theorem in short intervals, summing over the whole first interval in (6) gives
$$
 \sum_q\frac1{q-1}=(1+o(1))\frac{hA}{r_n\log A}.                       \tag{7}
$$
For clipped intervals the whole-interval upper bound $O_x(hQ/\log Q)$ suffices. To apply the short-interval theorem one can subdivide into intervals of length $Q^{\theta'}$, $17/30<\theta'<\theta$. Even the trivial bound on the final remainder costs $O(Q^{\theta'})=o(H/\log Q)$ primes. Strict endpoints affect at most two primes.

First take parents with $P(n)\le Q$. We may use (7) for $Q\le A\le2Q$ except in boundary layers of width $O_x(hQ^2)$. Outside $[Q,2Q]$ a parent that contributes must also lie in these layers. The change $y=Q(r_n-x)$ maps them into intervals of width $o(1)$ about $x/2$ and $x$, since $A/Q=(x+y/Q)/y$. The atomless limit in (4) implies that their total parent weight is $o(\log Q/Q)$. Their contribution to the clipped or ideal sum is $o(h)$. Elsewhere $A/r_n=Q/y$ exactly, and $\log A/\log Q\to1$ uniformly. Apply (4) to $\mathbf1_{[x/2,x]}(y)/y$ and use $M(Q)\log Q\to e^{-\gamma}$. The resulting sum equals
$$
 h\left(e^\gamma r\int_{x/2}^{x}\frac{dy}{y}+o(1)\right).
$$
The $O(1/Q)$ change in the $y$-endpoints from $r_n=x+y/Q$ is also absorbed by (4).

For the remaining parents $Q<P(n)=p\le2Q$, delete $p$. The prefix $n'=n/p$ satisfies $P(n')\le2Q$ and $x<r_{n'}\le x+C_x/Q$. All such $n'$ have total weight $O_x(\log Q/Q)$ by (4) and the right endpoint bound. For each $n'$ the sum of the possible multipliers $1/(p-1)$ is $O(1/\log Q)$. These parents have total weight $O_x(1/Q)$. Their terminal primes cost at most $O_x(hQ/\log Q)$ per unit parent weight by (7). This gives $O_x(h/\log Q)=o(h)$, proving (5).

## Summing the blocks

Use consecutive full blocks $(Q,2Q]$ starting from $Q=Z^a$, stopping at the largest endpoint at most $Z/\sqrt{\log Z}$. Their count is $((1-a)\log Z+O(\log\log Z))/\log2$. The remaining primes have $q\gg Z/\sqrt{\log Z}$. Boundedness of $J_q$ gives $C_q\ll \log q/q^2$ and hence $\sum_{q>Y} C_q\ll1/Y$ by the prime number theorem. The remaining contribution is $O(h\sqrt{\log Z})=o(h\log Z)$. This proves (2). The same argument gives
$$
 S_{Z^a<q\le Z^b}(h)/(h\log Z)\longrightarrow e^\gamma r(b-a)
 \qquad (30/43<a<b<1).
$$
One clipped dyadic block costs $O(h)$. The smaller prime contribution in (3) remains undecided at rational and irrational centres.

**Sources.** The integer Euler-product representation follows from equation (2) in [Tenenbaum, *A note on the distribution of some additive functions*](https://tenenb.perso.math.cnrs.fr/PPP/note-distr-add.pdf). The short-interval prime number theorem is [Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3](https://arxiv.org/abs/2405.20552). The inherited total-mass and two-sided arguments are in the 06:57 UTC December 4 worker run's negative/first-crossing-mass.md, negative/first-crossing-two-sided.md, and negative/prime-cutoff-differentiation.md. These analytic deductions have no formal verification receipt.
