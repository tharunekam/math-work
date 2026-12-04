# An explicit family that avoids one-prime approximations

Let $r(n)=\varphi(n)/n$ and let $F$ have the limiting law of the totient ratio. All logarithms are natural. The construction below gives explicit rules for selecting uncountably many interior irrational candidates. It also puts an upper bound on the mass contributed by the prime pattern used to construct each candidate. The total mass contributed by other patterns is unknown.

## Uniform separation from every one-prime extension

Start with a large odd prime $q_0$. Given the product $q=q_j$ of the primes already selected, choose an odd prime
$$
q+q/(\log q)^2<p<q+2q/(\log q)^2
$$
and set $q_{j+1}=qp$. Let $x$ be the infinite product of $1-1/p$ over the seed and all selected primes. The prime number theorem with the classical remainder permits a choice in each of two separated subintervals of this window. The denominators grow at least quadratically, so $0<x<1$. Disjoint choices separated by $\gg q/(\log q)^2$ change the immediate product by $\gg1/(q(\log q)^2)$, while all subsequent changes are $O(1/q^2)$. Retaining two choices gives uncountably many points. [An adequate prime number theorem is given by Tenenbaum–Toulmonde, equation (1.4).](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf#page=3)

For any point so constructed,
$$
\lim_{j\to\infty}\ \inf_{\substack{a\ {\rm prime}\\a\nmid q_j}}
 |q_j a x-\varphi(q_j a)|=x.
$$

To prove the formula, let $p$ be the first selected prime after $q$, let $s$ be the next one, and put $u=1-x/r(qp)$. The first omitted factor after $qp$ has loss $1/s$. The remaining tail has size $O(1/(qps))$, giving $u\sim1/s$. Since $p\sim q$ and $s\sim qp$, we have $p^2u\to1$. Define $A=(1-x/r(q))^{-1}$. Then
$$
A=\frac{p}{1+(p-1)u}
  =p-1+o(1).
$$
For every prime $a\nmid q$, the multiplicative formula for the totient gives the exact identity
$$
|q a x-\varphi(q a)|=\frac{q r(q)}{A}\,|a-A|.
$$
Every large odd prime differs by at least one from the even integer $p-1$. The prime $2$ is even farther away. Therefore the infimum of $|a-A|$ is at least $1-o(1)$, and it is at most $1+o(1)$ by taking $a=p$. Finally $qr(q)/A\to x$. This yields the stated limit.

The resulting $x$ is irrational. The true prefixes satisfy $\varphi(q)-qx=qr(q)/A\to x$. For rational $x=b/d$, the quantity on the left lies in $d^{-1}\mathbb Z$ and must eventually equal $x$. Two consecutive prefixes would then give $(q+1)(p-1)=qp+1$, hence $p=q+2$, inconsistent with the increasing offsets in the construction.

## Mass of an entire prescribed cylinder

The following bound holds at any fixed $0<x<1$. Suppose squarefree $m\to\infty$ satisfy $r(m)-x\ge c/m$ with $c>0$. Set $h=m^{-2}$ and $J=[x-h,x+h]$. Let $C_m$ mean that the selected primes up to $m$ are exactly the prime divisors of $m$ in the independent model. Then
$$
\mathbb P(C_m,\ X\in J)\ \ll_{x,c}\ \frac{h}{\log\log m}.
$$
Here $X=\prod_p(1-1/p)^{B_p}$ and the $B_p$ are independent with $\mathbb P(B_p=1)=1/p$. The estimate includes all configurations of the primes above $m$. In particular it applies along every prefix of the construction, for which $m(r(m)-x)\to x$.

Condition on $C_m$ throughout the next two paragraphs. Put $Y=K m\log m/\log\log m$, with $K$ a fixed sufficiently large constant depending only on $c$. For the finitely many primes $m<p\le Y$, replacing a selected prime by an unselected one gives the exact identity
$$
\mathbb E\!\left[1_{X\in J}\sum_{m<p\le Y}B_p\right]=
\mathbb E\!\left[\sum_{m<p\le Y}\frac{1-B_p}{p-1}
  1_{\{X(1-1/p)\in J\}}\right].
$$
This follows for each $p$ by conditioning on every other Bernoulli variable. With the product on the right fixed at $v$, an eligible prime satisfies $v\ge x-h\ge x/2$. On a dyadic block $P<p\le2P$, consecutive integer arguments of $v(1-1/p)$ are separated by $\gg_x P^{-2}$. At most $O_x(1+hP^2)$ primes are eligible, and each term has weight $O(1/P)$. Summing the geometric blocks bounds the left side by $O_x(m^{-1}+hY)$. In particular this bounds the conditional probability of hitting $J$ with at least one selected prime in $(m,Y]$.

If all these primes are absent, $X\in J$ requires $U=\sum_{p>Y}B_p/p\ge c/(2m)$ for large $m$, since $r(m)-X\le U$. For $\theta=\tfrac12Y\log\log Y$, the Euler product and $e^z-1\le z e^z$ for $z\ge0$ give
$$
\log\mathbb E e^{\theta U}
 \le \theta e^{\theta/Y}\sum_{p>Y}p^{-2}
 \ll \frac{\log\log Y}{\sqrt{\log Y}}.
$$
The bound $\sum_{p>Y}p^{-2}\ll1/(Y\log Y)$ follows by partial summation or dyadic blocks from $\pi(t)\ll t/\log t$. Independence and monotone convergence justify the infinite product. Exponential Markov now gives probability at most $m^{-3}$ for $K$ sufficiently large, since $\theta c/(2m)\sim (cK/4)\log m$.

Finally $\mathbb P(C_m)=\prod_{p\le m}(1-1/p)/\varphi(m)\ll_x 1/(m\log m)$ by Mertens' theorem and $r(m)\ge x$. Multiplying the conditional bound $O_x(m^{-1}+hY)+m^{-3}$ gives the result.

## Limit of this construction

If $F'(x)=D>0$, the total mass of $J$ is $2Dh+o(h)$. The entire prescribed cylinder above supplies $o(h)$. Consequently any successful disproof at one of these points must obtain its main term from other small-prime patterns. The prime choice and parity argument verify one-prime separation, but give neither the needed positive lower bound for that mass nor its two-sided asymptotic.

For two fresh distinct primes $a,b\nmid q$ the exact expression becomes
$$
|qabx-\varphi(qab)|
=\frac{qr(q)}A\,|A(A-1)-(a-A)(b-A)|.
$$
At an exactly even integer $A$ and odd $a,b$, the difference in absolute values is an odd integer. At the actual $A=p-1+o(1)$ it has an error proportional to $a+b-1$ under replacement by $p-1$. The one-prime parity estimate therefore does not extend uniformly when $a,b$ vary. Moreover, even controlling every bounded-length extension would leave patterns that omit a prime at an earlier stage.

The construction does not use any of the four pending helper obligations. The independent model, almost-everywhere vanishing, prior fixed-ratio asymptotics, and earlier necessary conditions are described in the public brief and in the accompanying alternate-pattern note. No priority is asserted for these elementary consequences. [Problem brief](https://lefttosolve.com/p/Erdos50.erdos_50) · [Classical Euler transform and continuity](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf)
