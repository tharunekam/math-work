# An unconditional diagonal probability estimate at the square-root scale

Let $P_X$ be the product of the primes through $X$ and $E_X(X)$ the number of residue phases that cover the first $X$ sites. For an absolute $c>0$ and all sufficiently large integers $X$,

$$
  E_X(X)/P_X \le \exp\left(-c\,\frac{\sqrt X\,\log\log X}{(\log X)^{3/2}}\right).
$$

In particular, the exponent exceeds $X^{1/2-\eta}$ for each fixed $\eta>0$ and all sufficiently large $X$. The [diagonal equivalence](RATE-STRENGTH.md) asks for every exponent $1-\eta$. This square-root estimate is a corollary of established sieve bounds and independent residue choices. Banks, Ford and Tao's multistage estimates use the same random-residue model. [Banks, Ford and Tao, Sections 5–6](https://doi.org/10.1007/s00222-023-01199-0)

## Freeze the early residue classes

Set $z=\lfloor\sqrt{X/\log X}\rfloor$, freeze any assignment at primes through $z$, and write $S$ for its surviving sites in $[1,X]$, with $m=|S|$. The lower bound for the interval sieve in Banks, Ford and Tao, equation (1.12), gives

$$
  m\gg X\log\log X/(\log X)^2
$$

uniformly. Their interval $[0,X]$ includes one extra endpoint. Removing it loses at most one site. Their real cutoff selects exactly the same primes as its floor. [Banks, Ford and Tao, equation (1.12)](https://doi.org/10.1007/s00222-023-01199-0)

For $z<p\le X$ every residue class modulo $p$ meets $S$ in at most

$$
  C\,\frac{X/p}{\log(2X/p)}
  \ll \frac{\sqrt X}{\sqrt{\log X}}
$$

sites. The progression indices form an interval of length at most $X/p+1$, and each earlier prime excludes one class of indices. This is the upper-bound sieve for progressions used in Section 2.3 of the same paper. For bounded $X/p$, the elementary row-size estimate suffices. The maximum of $u/\log(2u)$ on $1\le u\le X/z$ is $O((X/z)/\log(X/z))$. Choose an integer $L$ at least as large as all these row sizes with $L\ll\sqrt{X/\log X}$. [Banks, Ford and Tao, Section 2.3](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=10)

## Bound the chance of a complete cover

The remaining prime residues are independent under a uniform phase, by the Chinese remainder theorem. If $H_p$ counts the hits of prime $p$ in $S$, then $0\le H_p\le L$ and $\mathbb E H_p=m/p$. An empty final interval implies $\sum H_p\ge m$, counting multiple hits with multiplicity. For each fixed $t>0$, convexity on $[0,1]$ gives

$$
 \mathbb E e^{t H_p/L}\le 1+(e^t-1)\frac{m}{pL}.
$$

The exponential Markov inequality, independence, and $1+v\le e^v$ give the conditional upper bound

$$
 \exp\left(-\frac mL\left[t-(e^t-1)\sum_{z<p\le X}\frac1p\right]\right).
$$

The reciprocal-prime sum tends to $\log 2<1$ by Mertens' theorem. Choosing a small fixed positive $t$ makes the bracket bounded below by a positive absolute constant. Substituting the bounds on $m$ and $L$ and averaging over the early residues proves the estimate. Using only the elementary cap $L\le X/z+1$ gives the same square-root exponent with $(\log X)^{5/2}$ in the denominator.
