# The simultaneous scalar strips cannot cover a fixed-coefficient tail

Fix $k\ge2$ and an admissible reduced coefficient ratio $b/a>1$ from
the consecutive-product reduction. Its positive $k$th root
$\alpha=(b/a)^{1/k}$ is irrational: a prime exponent in $b/a$ is nonzero
and has absolute value at most $\lfloor\log_2 k\rfloor<k$.
Write $x=n+(k+1)/2$ and $y=m+(k+1)/2$ for the actual, possibly
half-integral centers.

**Proposition.** Fix $E\ge0$. For all sufficiently large $x$, every
choice of integer starts satisfying $|y-\alpha x|\le E$ satisfies,
simultaneously for every coprime $u\ge2$, $v\ge1$, the scalar
inequality obtained from the selected-term argument:
$$
 \log\frac{2u m}{(u+1)k}
 <
 \frac{c u}{(u-1)(k-1)}
 \left(|v y-u x|+\frac{(u+v)(k-1)}2\right),\qquad c=1.03883 .
$$
The threshold is effective for fixed $k,a,b,E$. No actual integral
solution of the product equation is assumed here.

Put $S=\log(2m/k)$, which tends to infinity with $x$. If $u+v\ge2S/c$,
the last term on the right is already at least $uS/(u-1)>S$. For the
remaining slopes $u+v<2S/c$. Since $b v^k-a u^k$ is a nonzero integer,
factor the difference of powers to obtain
$$
 |v\alpha-u|\ge \frac{1}{ak\,\max(v\alpha,u)^{k-1}}
 \ge \frac{1}{ak[\max(\alpha,1)\,2S/c]^{k-1}} .
$$
Consequently
$$
 |v y-u x|\ \ge\
 \frac{x}{ak[\max(\alpha,1)\,2S/c]^{k-1}}-\frac{2ES}{c}.
$$
Since $m=\alpha x+O_{k,E}(1)$, the lower bound exceeds $(k-1)S/c$
for all sufficiently large $x$, uniformly over the remaining $u,v$.
The scalar inequality follows in this case as well. Each domination
here has an effectively computable threshold since it compares a
fixed power of $\log x$ with $x$.

In particular large disjoint pairs satisfying all the scalar strips
exist: take increasing $n$ and round $\alpha x$ to an admissible center
$y$. Genuine positive solutions of the centered product equation would
satisfy the stronger $|y-\alpha x|=O_k(1/x)$ by expansion of the
paired factors. They are therefore in the automatic region too. For
fixed $k$, neither a conjunction nor a nonnegative weighted sum of
these scalar inequalities can supply a contradiction on this tail.

## The exact ambient LCM has the same limitation

Let $h=(k-1)/2$, $L=u+v$, $C=\max(1,\alpha)$, and
$K=1/(ak C^{k-1})$. Write $H=|v y-u x|+hL$. The same
integer norm bound, without splitting into two ranges, yields
$$
 \frac{K x}{L^{k-1}}\le x|v\alpha-u|
 \le |v y-u x|+Ev\le(1+E/h)H .
$$
Since $L\le H/h$, every direction obeys the uniform lower bound
$$
 H^k\ge\frac{K h^{k-1}x}{1+E/h}.
$$
Thus $H$ eventually dominates every fixed multiple of $\log x$.
For $N=\lfloor H\rfloor$, write $\lambda_N=\operatorname{lcm}(1,\ldots,N)$.
Every $\binom Nj$ divides $\lambda_N$: the factorial formula
for its $p$-adic valuation is a sum of terms in $\{0,1\}$, vanishing
for $p^e>N$. The largest coefficient is at least $2^N/(N+1)$, so
$$
 \lambda_{\lfloor H\rfloor}\ge 2^{\lfloor H\rfloor}/(\lfloor H\rfloor+1)
 >(m+k)^k
$$
for all sufficiently large $x$, uniformly in $u,v$. The final comparison
follows from $m=\alpha x+O_{k,E}(1)$ and $H\gg_{k,a,b,E}x^{1/k}$.
In particular the exact ambient LCM is then larger than the product
of every subset of either interval. Keeping its exact size in each
separate direction cannot give a contradiction, even before passing
to an exponential upper estimate or averaging factorial defects.
Divisibility by this integer and the common ownership of individual
prime powers across directions retain information beyond its size.

There is an explicit cutoff uniform in both $k$ and the ratio: if
$k\ge2$, $x\ge(1000k)^{2k}$, and $|y-\alpha x|\le4h$, then every
direction already has $\lambda_{\lfloor H\rfloor}>(m+k)^k$. In
particular the claim applies to every product-equation solution in
this region. Indeed the geometric means of the factors in the two
blocks lie in $[x-h,x+h]$ and $[y-h,y+h]$ and have ratio $\alpha$;
hence $|y-\alpha x|\le(1+\alpha)h<4h$.

To verify the cutoff, $ak\le\lambda_k<3^k$ and $C<3$ give
$K\ge 3^{-2k}$. Since $h\ge k/4$ and $(5h)^{1/k}\le3$, putting
$Y=x^{1/k}$ gives $H\ge kY/108$. For $H\ge10$,
$\log\lambda_{\lfloor H\rfloor}\ge H/4$: indeed
$\log(N+1)/N$ decreases for $N>0$, so for $N\ge9$ one has
$\log2-\log(N+1)/N>1/3$, and $N\ge9H/10$. Also $m+k=y+h\le
3x+5h\le4x$. Since $Y\ge(1000k)^2$, $\log Y\le\sqrt{Y}$ gives
$k\log Y\le Y/1000$, and $\log4\le Y/1000$. Consequently
$$
 \log\lambda_{\lfloor H\rfloor}\ge kY/432>
 k\log4+k^2\log Y\ge k\log(m+k)
$$
simultaneously for every admissible length, ratio and projection.
