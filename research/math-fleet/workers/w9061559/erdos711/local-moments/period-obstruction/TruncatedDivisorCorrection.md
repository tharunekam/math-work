# A second-order correction to the first integer with many small divisors

Let $\tau_n(x)$ count the positive divisors of $x$ at most $n$. For a fixed $0<\theta<1$, let $T_n$ be the smallest positive integer $x$ for which $\tau_n(x)\ge\lceil n^\theta\rceil$. Write $D=1-\theta$, $L=\log n$, and $s=\log L$. Then
\[
 \log T_n=(D/e)^{1/D} L^{1/D}
 \left(1-\frac{1}{2D s^2}+O_\theta(s^{-3})\right).
\]
The same estimate holds when the logarithm of the target divisor count is $\theta L+O(L/s^4)$, with the new implied constant allowed to depend on the target error bound. Thus bounded powers of $\log n$ multiplying or dividing $n^\theta$ preserve the stated correction.

## The extremal function

Put $U=cL^{1/D}$ and $M_n(c)=\max_{\log x\le U}\log\tau_n(x)$. All error terms below are uniform when $c$ ranges over a fixed compact subinterval of $(0,\infty)$. Define
\[
 k=\log c,\quad A=D\log D-D^2 k,\quad B=D-A,\quad K=1-Dk .
\]
We prove
\[
 \frac{M_n(c)}L=\theta+\frac{B}{s}+\frac{BK}{s^2}
 +\frac{B(K^2+1)+A^2/(2D)}{s^3}+O(s^{-4}).
\]

Let $y$ be the largest prime for which the primorial through $y$ has logarithm at most $U$, and put $w=\log y$. The classical prime number theorem with remainder gives $w=s/D+k+O_N(s^{-N})$ for each fixed $N$. Indeed, the logarithmic jump between successive primorials is $O(\log y)$ and $\sum_{p\le y}\log p=y+O(y\exp(-c_1\sqrt{\log y}))$ for some $c_1>0$.

Select each prime $p\le y$ independently with probability $1/(1+p^\sigma)$, and let $S$ be the logarithm of their product. Choose $\sigma$ such that $\mathbb ES=L-L^{2/3}$. Evaluating its continuous strictly decreasing mean at any two fixed tilts on opposite sides of $\theta$ shows that this choice exists and stays in a compact subset of $(0,1)$. Write $g=1-\sigma$. Partial summation of the prime number theorem yields, for each fixed $N$,
\[
 \mathbb ES=\frac{y^g}{g}(1+O_N(s^{-N})),\qquad
 \sum_{p\le y}p^{-\sigma}=\operatorname{li}(y^g)(1+O_N(s^{-N})).
\]
For the second estimate the main integral is $\int_2^y t^{-\sigma}/\log t\,dt$. For both estimates one can split at $\sqrt y$. The part below that point has relative size exponentially small in $w$, and above it the PNT error saves every power of $w$. Replacing $p^{-\sigma}$ by $1/(1+p^\sigma)$ in the mean costs at most $\sum_{p\le y}(\log p)p^{-2\sigma}$, which has the same power savings relative to $y^g$. The logarithms of $\prod_{p\le y}(1+p^{-\sigma})$ and $\prod_{p\le y}(1-p^{-\sigma})^{-1}$ likewise differ from $\sum_{p\le y}p^{-\sigma}$ by $O(\sum_{p\le y}p^{-2\sigma})$.

A Rankin upper bound on $\tau_n(x)$ is $e^{\sigma L}\prod_{p\mid x}(1-p^{-\sigma})^{-1}$. Replacing the distinct prime factors by the same number of smallest primes only increases that product. The resulting product is bounded by the one through $y$ since $\log x\le U$. For a lower bound take $x$ equal to the primorial itself. The variance of $S$ is at most $w\mathbb ES=O(Ls)$, so $L-2L^{2/3}\le S\le L$ with probability $1-o(1)$. Each divisor in that interval has probability at most $e^{-\sigma(L-2L^{2/3})}/\prod_{p\le y}(1+p^{-\sigma})$. These bounds give
\[
 gw-\log g=s+O_N(s^{-N}),\qquad
 M_n(c)/L=1-g+\operatorname{li}(y^g)/L+O_N(s^{-N}).
\]

## Coefficients and inversion

Solving the first equation to successive powers of $1/s$ gives
\[
 g=D+\frac A s+\frac{AK}{s^2}
     +\frac{AK^2-A^2/(2D)}{s^3}+O(s^{-4}).
\]
The logarithmic integral expansion and $y^g/g=L(1+O_N(s^{-N}))$ give
\[
 \frac{\operatorname{li}(y^g)}L
 =\frac1w\left(1+\frac1{gw}+\frac2{(gw)^2}+O(s^{-3})\right)
 =\frac D s+\frac{DK}{s^2}+\frac{D(K^2+1)-A}{s^3}+O(s^{-4}).
\]
Subtracting the first expansion from one and adding the second proves the extremal formula.

At $k_0=(\log D-1)/D$, one has $A=D$ and $B=0$. The first two corrections to $M_n(e^{k_0})/L$ vanish. Its next coefficient is $D/2$. Since $B$ changes with $k$ at rate $D^2$, the required shift in $k$ is $-1/(2D s^2)$. More explicitly, use $k=k_0-1/(2D s^2)\pm C/s^3$. Uniformity of the remainder gives values of $M_n(e^k)$ on opposite sides of $\theta L$ for a sufficiently large constant $C$. Monotonicity and exponentiation give the stated estimate for $\log T_n$.

## Standard analytic inputs

The prime number theorem remainder may be taken in the de la Vallée-Poussin form for $\pi(x)$ and transferred to the Chebyshev function by partial summation. [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/De_la_Vall%C3%A9e-Poussin_theorem)

The logarithmic integral is $\operatorname{Ei}(\log x)$ and its positive-axis asymptotic expansion has coefficients $1,1,2,6,\ldots$. [NIST DLMF 6.2.8](https://dlmf.nist.gov/6.2.E8) · [NIST DLMF 6.12.2](https://dlmf.nist.gov/6.12.E2)
