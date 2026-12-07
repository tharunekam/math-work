# A uniform probability bound for variable dense-prefix thresholds

Let the independent geometric valuations satisfy $\Pr(V_p=j)=(1-p^{-1})p^{-j}$. List the active primes increasingly and multiply them with their full exponents. Call a finite initial product $\theta$-dense if each of its distinct primes $p$ satisfies $p\le\theta(d)$ for the product $d$ preceding $p$. The first preceding product is 1.

**Lemma.** Fix $k\ge0$. For $C>0$, $q\ge2$, $X\ge2$, let $\theta_q(d)=Cqd(\log(2qd))^k$. Then
\[
\Pr(\text{some initial }\theta_q\text{-dense product is at least }X)
\ll_k \min\!\left\{1,\frac{\log(2q)+\log^+ C}{\log X}\right\}.
\]
In particular, for fixed $C$ the dependence on the initial multiplier is linear in $\log(2q)$.

## Uniform counting input

Let $\mathcal B_{z\theta}$ denote the integers whose successive distinct primes obey the threshold $z\theta(d)$, and let $P^+(a)$ be the largest prime factor. Pomerance and Weingartner's Proposition 1 shows, uniformly for $x,y\ge2$ and $z\ge1$, that
\[
\#\{a\le x:a\in\mathcal B_{z\theta},\ P^+(a)\le y\}
\ll_{\theta}\frac{x\log(2z)}{\log x}\exp\!\left(-\frac{\log x}{3\log y}\right)
\]
when their fixed base function satisfies $\theta(d)\ll d\,\ell(d)$; their $\ell(d)$ grows faster than every fixed power of $\log d$. In version 3 of the paper the precise definition with the multiplier $z$ and the proposition are on page 5. [Paper, Proposition 1](https://arxiv.org/pdf/2007.11062#page=5) · [Published article](https://doi.org/10.1007/s11139-020-00354-y)

Take $L(d)=\log(2d)/\log 2$ and the fixed function $\theta(d)=2dL(d)^k$. We have $\log(2qd)\le\log(2q)L(d)$, so $\theta_q(d)\le z\theta(d)$ with $z=\max\{1,Cq(\log(2q))^k\}$. Thus $\log(2z)\ll_k\log(2q)+\log^+ C$. The counting constant depends only on the fixed function determined by $k$.

## From counting to the probability of ever reaching X

For $a>1$, the event that the product through $P^+(a)$ is exactly $a$ has probability
\[
\frac{M(P^+(a))}{a},\qquad M(y)=\prod_{p\le y}(1-1/p)\ll\frac1{\log y}.
\]
This follows by prescribing every valuation through the last prime. An initial dense product at least $X$ supplies at least one such $a\in\mathcal B_{z\theta}$. A union bound suffices, irrespective of how many later dense products occur.

In a block $T\le a<2T$, put $x=2T$ and divide the possible largest prime factors into ranges
\[
2^{-j-1}\log x < \log P^+(a)\le 2^{-j}\log x,\qquad j=0,1,\ldots .
\]
In a nonempty range $y=x^{2^{-j}}\ge2$. Each cylinder there costs at most $O(2^j/(T\log x))$. The counting estimate bounds the number of cylinders by $O_k(x\log(2z)e^{-2^j/3}/\log x)$. Summing $2^j e^{-2^j/3}$ gives
\[
\sum_{\substack{T\le a<2T\\ a\in\mathcal B_{z\theta}}}\frac{M(P^+(a))}{a}
\ll_k \frac{\log(2z)}{(\log(2T))^2}.
\]
Finally sum over $T=2^hX$, $h\ge0$. The series of inverse squared logarithms is $O(1/\log X)$. This proves the lemma directly, including an infinite sequence of potential dense prefixes.

## Restarting after a stopped prime

Conditional on any stopped prime history, the remaining coordinates are independent. Add fresh independent coordinates below the stopping prime and increase squarefree exponents to geometric exponents. On a successful original trajectory, every inserted prime before the next original prime is at most that next prime, and its preceding product is at least the original preceding product. Since $\theta_q$ is nondecreasing, every inserted prime passes the test; so does each original prime. The enlarged process has reached at least the original product by the original crossing. Consequently the bound also applies to an independent continuation with an arbitrary lower cutoff. For a starting product $q$, a crossing of total size $W$ uses $X=W/q$ whenever $W/q\ge2$.

The lemma supplies the uniform counting estimate for the exceptional-set argument. Applying it to an initial multiplier that depends on future prime coordinates requires a separate probabilistic argument.
