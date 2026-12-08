# Composite intervals for a variable number of polynomial centers at prime inputs

Let $P_j(s)=s^2+j(s-1)(s-2)$. Fix $\epsilon>0$. For all sufficiently large $X$ the following bounds hold for at least $X^{1-\epsilon}$ primes $s$ in $[X/2,X]$. The set of inputs may depend on $X$ and on the number of centers. Every integer in each specified closed interval is composite.

* For fixed $0<a<1$, one can take $0\le j\le\lfloor\exp((\log_2X)^a)\rfloor$ with halfwidth at least $c_{\epsilon,a}\log X\,(\log_2X)^{1-a}$.
* There is a fixed $C>0$ such that one can take $0\le j\le\lfloor\log X/(\log_2X)^C\rfloor$ with halfwidth at least $c_\epsilon\log X$.

For intermediate counts the first proof gives an explicit tradeoff. Write $x=\eta\log X$, $S=\log x$, $T=\log S$ and $L=T+\log(J+2)$. There are absolute $K$ sufficiently large and $\delta>0$ sufficiently small such that for $1\le J\le x^\delta$ one can take halfwidth $\lfloor c xS/(uT)\rfloor$ with $u=KL/\log L$. Here $\eta>0$ can depend on $\epsilon$. When $J$ is a fixed power of $\log_2X$, this includes the classical Rankin halfwidth in the [first progression theorem](progressions-of-centers.md). The argument uses the same published analytic inputs as [the simultaneous prime-input theorem](simultaneous-prime-inputs.md). These are paper deductions.

## Common labels in the tradeoff

Take $z=x^{1/u}$ and $y=c xS/(uT)$. After fixing $K,c$, decrease $\delta$ so that $z>S$, $\log u/(2\log z)\le1/4$ and $y\ge 2x$ throughout the stated range for large $x$. Also $y\le xS/8$ for large $x$. From each relevant exceptional modulus in the Alford–Granville–Pomerance prime progression theorem exclude one of its prime factors. Their set $E$ has bounded cardinality. At primes outside $E$ assign $s=1$ for $p\le S$ and $z<p\le x/4$, and $s=2$ for $S<p\le z$. For $v=t+1$, the two tests are $v=0\bmod p$ and $v+3=0\bmod p$, respectively. They apply to every $P_j$.

If a surviving $v\ne0$ has a prime factor $\ell>x/4$ outside $E$, write $v=\pm m\ell$ with $m<S$ supported on $E$. The ordinary two-form upper-bound sieve on $\ell$ and $\pm m\ell+3$ gives uniformly
$$
\#\{\ell\ \text{for fixed }m\}\ll \frac{y}{mS}\frac{\log S}{\log z}.
$$
Indeed $\ell>x/4$ restricts $m<4(y+1)/x$ and gives interval length comparable to $x$ or larger when counting up to $(y+1)/m$. Sieve $\ell$ for primality and impose avoidance of the second linear form only at $S<p\le z$ outside $E$. The dimension-two upper sieve at a fixed level below $x^{1/2}$ gives the first prime factor $1/S$. The further product gives $O(\log S/\log z)$. Here $m<S$, $p>S>3$, and the coefficients give distinct excluded classes throughout the middle band. The bounded exceptional set changes this product by a bounded factor. The standard Selberg upper-bound remainder is uniform since $z=x^{o(1)}$ and one may cap the first prime sieve at $x^{1/20}$. Details of this precover are also in the companion proof. The reciprocal sum over $E$-smooth $m$ is at most $2^{|E|}$. Thus $O(yuT/S^2)=O(x/S)$ common repairs suffice. Assign $s=1\bmod\ell$ for every distinct such $\ell$. Each lies above the previous cutoff, avoids $E$, and divides every $P_j(s)+t$ for the corresponding offset.

All other surviving $|v|$ have factors in $\{p\le z\}\cup E$, including the case $|v|=1$. This formulation keeps all multiples of moving exceptional primes in the smooth estimate when they have no available large prime factor. It avoids multiplying a $y/z$ error by $J$.

## The smooth cost

Set $\sigma=1-\log u/(2\log z)$. Since $y+1\ge x$, Rankin's inequality bounds the number of positive residual magnitudes of the latter type by
$$
(y+1)\exp\{-\tfrac12u\log u+O(T+\sqrt u\log u)\}.
$$
For the Euler factor, sum $1/p$ to $z$ and use
$p^{1-\sigma}-1\le(1-\sigma)\log p\,\sqrt u$ together with $\sum_{p\le z}\log p/p\ll\log z$. The higher-power contribution is uniformly bounded for $\sigma\ge3/4$. The extra Euler factors from $p\in E$ above $z$ have product $O(1)$. Uniformly for $L\ge T\to\infty$, $u\log u=(K+o(1))L$ and $\sqrt u\log u=o(u\log u)$. Choose $K$ large enough that the display is $O(y\exp(-4L))$. Even after multiplying by $J+1$, the total individual repairs cost $o(x/S)$. The case $v=0$ is already covered by at least one of the small old primes.

For each residual $(j,t)$ the common root construction of the companion proof produces a new prime $q\le x^{O(1)}$ and a nonzero input class such that $q\mid P_j(s)+t$. All preceding labels and $E$ are excluded; if $P_j(0)+t=0$ the prime input itself is already a proper divisor. The uniform coefficient bound is $O(J+y)=x^{O(1)}$, and there are $O(x/S)$ preceding labels with size $x^{O(1)}$. The modulus therefore has logarithm $O(x)$. Alford–Granville–Pomerance on the common unit class, as in the companion proof, supplies at least $X^{1-\epsilon}$ primes after $\eta$ is fixed sufficiently small. For the first displayed specialization $L\asymp S^a$, $\log L\asymp aT$, so $y\gg_{\epsilon,a}xS^{1-a}$.

## A single class for almost logarithmically many centers

Take instead $y=x$. At every prime $p\le x+1$ outside $E$ assign $s=1\bmod p$. For a nonzero $v=t+1$ with $|t|\le x$, either a nonexceptional prime divides it and all centers are covered, or $|v|$ is $E$-smooth. There are $O((1+\log x)^{|E|})$ positive $E$-smooth integers up to $x+1$, by choosing the exponent of each prime independently between $0$ and $\log_2(x+1)$ in base two. The choice $v=0$ is already covered. A uniform bound $D$ on $|E|$ is provided by the prime progression theorem. Choose fixed $C>D+2$. Then for $J\le\log X/(\log_2 X)^C$ there are $O(x/\log x)$ individual quadratic repairs counting every sign, offset and index. The logarithm of the common modulus is again $O(x)$. The same prime-count lower bound and proper-divisor test finish this case. The moduli vary with $X$ and the statements concern every sufficiently large $X$.

For both arguments, any fixed reduced input class $\alpha\bmod M$ may be specified in advance by replacing $1,2$ in the slope by fixed $a,b$ as in the companion construction. Use the fixed difference $b^2-a^2$ in the sieve and include prime factors of $a$ in the bounded exceptional set. The implied constants and the permissible exponent $C$ may then depend on the fixed progression.
