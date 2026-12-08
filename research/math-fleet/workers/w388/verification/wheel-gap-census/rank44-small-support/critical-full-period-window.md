# Critical window for the full-period repetition weight

Use the gap count $F(R)$ and the weighted sum $G_\theta(X)$ from [Counting long gaps in full modulus periods](full-modulus-gap-statistics.md). All logarithms are natural. Put $L=\log X$, $\ell=\log L$, and $\theta=1-u/L$. Define
\[
 C_0=\sum_{\omega(R)=44}\frac{F(R)}{R\prod_{p\mid R}\log p}.
\]
Both this sum and the sum defining $C_1$ below run over squarefree integers.

For a squarefree $K$ with 43 prime factors, let $F_*(K)$ count the units $a\bmod K$ for which exactly one of $a+1,\dots,a+615$ is a unit modulo $K$, and put
\[
 C_1=\sum_{\omega(K)=43}\frac{F_*(K)}{K\prod_{p\mid K}\log p}.
\]
Both constants are finite and positive. The 40-prime extremal core $D$ and any three distinct primes at least 307 give an example with $F_*(K)=48$.

Fix $0<\epsilon<1$. Suppose $u\to\infty$ and $u\le(2-\epsilon)\ell$. The two terms in
\[
 G_\theta(X)=
 \left(\frac{C_0}{43!}+o(1)\right)X^\theta L^{43}
 +(C_1+o(1))\,\frac{X L^{42}}{u^{43}}
\]
count disjoint classes of moduli: the first has all its prime factors at most $\sqrt X$, and the second has one prime above $\sqrt X$. In particular when
\[
 u=\ell+43\log\ell+t+o(1)
\]
with $t$ fixed, the probability of having a prime factor greater than $\sqrt X$, under the normalized weight, tends to
\[
 \frac{C_1e^t}{C_0/43!+C_1e^t}.
\]
Within this two-term range the probability tends to zero or one whenever $e^u/(L u^{43})$ tends to zero or infinity, respectively. Conditioned on the first class, the radical converges in total variation to the $C_0$ distribution. Conditioned on the second class, deleting the single large prime leaves a radical converging in total variation to the $C_1$ distribution.

## All prime factors at most the square root

For a fixed $R$, the geometric summation and equidistribution proof of the full-period counting formula still applies as $\theta\to1$. Its fractional-part integrand and prefactor converge uniformly to their $\theta=1$ values. This gives the individual limit $F(R)/(43!R\prod_{p\mid R}\log p)$ after normalization by $X^\theta L^{43}$.

A uniform tail bound justifies summation. Qualifying radicals contain 2. Summing its extra powers first and bounding the 43 other exponent ranges gives a multiple of $F(R)/(R^\theta\prod_{p\mid R,\,p>2}\log p)$ for the normalized mass. As in the fixed-weight theorem, $F(R)\le615^{44}$. Write $\delta=u/L$. Partial summation and $\pi(t)\ll t/\log t$ give, for fixed $y\ge3$ and large $X$,
\[
 \sum_{y<p\le\sqrt X}\frac{p^{-1+\delta}}{\log p}
 \ll \frac{1}{\log y}
       +\frac{u e^{u/2}}{L}+\frac{e^{u/2}}{L^2}.
\]
For example, after changing variables to $v=\log t$ the integral is bounded by a constant times $\int_{\log y}^{L/2} e^{\delta v}\,dv/v^2$. On $v\le L/u$ use $e^{\delta v}\le e$; on the rest use $e^{\delta v}\le e^{u/2}$. The boundary term at $\sqrt X$ gives the last term. The two $X$-dependent terms vanish uniformly under $u\le(2-\epsilon)\ell$. The sum including all odd primes up to $\sqrt X$ is bounded. On multiplying 43 such factors, the contribution with at least one prime above $y$ has limit superior $O(1/\log y)$. This proves tightness and the stated convergence for the first class.

## One prime above the square root

For $p>615$ coprime to $K$ we have the exact identity $F(Kp)=F_*(K)$. Fix a unit $a\bmod K$. Since $H(43)=610$, the next 615 sites contain at least one $K$-unit. They are pairwise distinct modulo $p$, so one $p$-class can remove at most one of them. If exactly one occurs, the required class is unique and preserves $a$ as a unit, since its distance from $a$ is positive and below $p$. The Chinese remainder theorem then gives exactly one starting residue modulo $Kp$. This proves the identity, including its zero cases, and also yields $F_*(K)\le615^{44}$ from the previous uniform bound. Absolute convergence of $C_1$ follows from $\sum_p1/(p\log p)<\infty$.

For large $X$, the single prime $p>\sqrt X$ occurs to the first power. Write the rest of the modulus as $Km$ with $m$ supported on the primes of $K$. The full contribution of each fixed $K$ is exactly
\[
 F_*(K)
 \sum_{\substack{m\ {\rm supported\ on}\ K\\Km\le\sqrt X}}
 m^\theta\left(\pi\!\left(\frac{X}{Km}\right)-\pi(\sqrt X)\right).
\]
The prime being counted exceeds every prime factor of $K$. The total tilted mass
$Z_K(\delta)=\sum_m m^{-\delta}=\prod_{q\mid K}(1-q^{-\delta})^{-1}$
satisfies $\delta^{43}Z_K(\delta)\to1/\prod_{q\mid K}\log q$. Under the probability weights $m^{-\delta}/Z_K(\delta)$,
\[
 \mathbb E(\log m)=\sum_{q\mid K}\frac{\log q}{q^\delta-1}\le43/\delta.
\]
Thus $\log(Km)=o(L)$ with probability tending to one for fixed $K$; for example, restrict to $\log m\le L/\sqrt u$. On this set the prime number theorem gives the prime-count difference uniformly as $(1+o(1))X/(KmL)$. Everywhere in $Km\le\sqrt X$ that difference is $O(X/(KmL))$, so the omitted tilted tail is negligible. The contribution divided by $X\delta^{-43}/L$ therefore tends to $F_*(K)/(K\prod_{q\mid K}\log q)$.

For all $K\le\sqrt X$, the same elementary upper bound on the prime count and $\delta/(1-q^{-\delta})\le 1/\log q+\delta$ bound its normalized contribution by
\[
 C\,\frac{F_*(K)}K\prod_{q\mid K}\left(\frac1{\log q}+\delta\right).
\]
The sum of the additional one-prime terms $\delta/q$ up to $\sqrt X$ is $O(u\log L/L)=o(1)$. The other one-prime terms have a convergent series with tail $O(1/\log y)$ above $y$. Expanding the 43-fold product as before proves tightness of $K$ and the second asymptotic. Finally the ratio of the two scales is $e^u/(Lu^{43})$, which tends to $e^t$ at the asserted center.


## Size of the large prime inside its sector

In the one-large-prime class write the modulus as $M=Kmp$ as above. The macroscopic length of the prime and its finer deficit have the limits
\[
 \frac{\log p}{\log X}\longrightarrow 1\quad\text{in probability},\qquad
 \frac{u}{\log X}\log\frac Xp\ \Longrightarrow\ \operatorname{Gamma}(43,1).
\]
Moreover $M/X$ tends to the uniform law on $[0,1]$, independently of the limiting 43-prime core and of this gamma variable.

Indeed, with $K$ fixed the preceding prime-count comparison approximates the law on the exponents of $m$ in total variation by the product distribution proportional to $m^{-\delta}$. Each individual exponent $a_q$ has $\Pr(a_q\ge j)=q^{-\delta j}$, so the 43 independent variables $\delta a_q\log q$ converge jointly to independent exponential variables of mean one. Their sum tends to $\operatorname{Gamma}(43,1)$. Tightness of $K$ proved above allows these fixed-core limits to be mixed.

For $0<z\le1$, imposing $M/X\le z$ replaces the upper prime endpoint by $zX/(Km)$; for $\log m\le L/\sqrt u$ this changes the count by a factor $z+o(1)$ uniformly for fixed $K$. This proves the uniform law and independence from any bounded statistic of the tilted exponents and the limiting core. In particular $\log(X/M)$ is tight. Since $\delta\log K$ tends to zero in probability as well, the identity $\delta\log(X/p)=\delta\log K+\delta\log m+\delta\log(X/M)$ proves the finer assertion. The same limit and $u\to\infty$ give $\log p/\log X\to1$.

In the small-prime class, tightness of the radical implies that its largest prime factor has logarithm $o(\log X)$ in probability. Consequently at the critical center the unconditional random variable $\log P^+(M)/\log X$ tends to a Bernoulli variable with success probability given by the displayed crossover formula.
