# A sublinear bound for prime divisors of covering periods

Let a full arithmetic-progression cover of the Fibonacci shifts have an inclusion-minimal subcover of $k$ distinct odd primes. For every prime $q\ge7$ dividing their joint normalized state period,
\[
q^4\le8000k^3.
\]
The earlier elementary bound $3q<4k+6$ gives the stronger restriction for small covers. The sublinear exponent applies as $k$ grows.

## One characteristic on the private top-layer grid

The established private-fiber argument gives a grid of $q^2$ ordered pairs. Primes of smaller period valuation miss the grid. For every participating prime $p$, the Binet coordinates run independently through translates of the group of $q$th roots of unity. Absorb the translates into nonzero coefficients. The number $H_p$ of grid points hit by $p$ equals the number of solutions in $\mu_q^2$ of
\[
ax+b/x+dy+e/y=c.
\]
The two Fibonacci parities give $ab/de=5$ or $-5$. Since $q\mid p^2-1$ and $p,q$ are odd, $p=2mq+1$ or $2mq-1$ for an integer $m\ge1$. In particular $p\ge13$, $p\ne q$, and $ab\ne de$.

Work over an algebraic closure in characteristic $p$. The displayed curve has bidegree $(2,2)$ and is geometrically irreducible. Its discriminant as a quadratic in $y$, after clearing powers of $x$, factors as
\[
(a x^2-(c+2\sqrt{de})x+b)(a x^2-(c-2\sqrt{de})x+b).
\]
The two quadratics are coprime, since their difference is a nonzero multiple of $x$ and neither vanishes at zero. If the product were a square, each would have a double root. Then $(c+2\sqrt{de})^2=(c-2\sqrt{de})^2=4ab$, giving $c=0$ and $de=ab$, a contradiction. The coefficients of the quadratic in $y$ have no nonconstant common factor. This argument includes the singular fibers.

The four corners are the only boundary points in $\mathbb P^1\times\mathbb P^1$. At the zero-zero corner the local equation has first-order part $by+ex$. Inverting either coordinate gives the same form with other nonzero coefficients. Each corner is smooth and the two local affine coordinates both vanish simply. Consequently the valuation vectors of $x,y$ at infinity are $(\pm1,\pm1)$ in all four combinations. They imply multiplicative independence modulo constants. A bidegree-$(2,2)$ curve has arithmetic genus one, so its normalization has genus $g\le1$. The normalization has four boundary points, giving $\chi=4+2g-2\le4$. Each projection has degree two. The functions $x^q,y^q$ have degree $2q$, are multiplicatively independent, and have nonzero differentials because $p\nmid 2q$.

Theorem 2 of Corvaja and Zannier, also expressed by their Corollary 2, gives
\[
 H_p\le\max\{3\sqrt[3]{32}\,q^{2/3},\,48q^2/p\}.
\]
Every affine singular point has at least one point of the normalization over it, so counting on the normalization gives the required upper bound for distinct affine points. For the stated constants see Pietro Corvaja and Umberto Zannier, *Greatest common divisors of $u-1,v-1$ in positive characteristic and rational points on curves over finite fields*, JEMS 15 (2013), pp. 1929–1930. https://doi.org/10.4171/JEMS/409

## Summing the actual characteristics

If $p\ge5q^{4/3}$ both terms are at most $10q^{2/3}$. For the remaining primes, $p=2mq\pm1$ implies $m\le 3q^{1/3}$. Each $m$ accounts for at most two distinct contributing primes, and the sum of their reciprocals is at most
\[
\frac{1}{2mq-1}+\frac{1}{2mq+1}
=\frac{1}{mq}\frac{1}{1-(2mq)^{-2}}\le\frac{196}{195mq}.
\]
This uses $q\ge7$. A union bound over the $k$ covering primes therefore gives, with $H_n^\ast=\sum_{j=1}^n 1/j$,
\[
q^2\le 10kq^{2/3}+49qH^\ast_{\lfloor3q^{1/3}\rfloor}.
\]
Indeed $48\cdot196/195<49$.

For $q\ge512$, the harmonic index is at least 24. For $n\ge7$, $H_n^\ast\le\sqrt n$. The base follows from $H_7^\ast=363/140$, and induction uses $1/(n+1)\le\sqrt{n+1}-\sqrt n$. Since $3\cdot98^2<2^{15}=512^{5/3}$, one has
\[
49H^\ast_{\lfloor3q^{1/3}\rfloor}\le49\sqrt3 q^{1/6}\le q/2.
\]
Absorption and division by $q^{2/3}$ now give $q^{4/3}\le20k$. If $7\le q\le512$, the previously proved bound $3q<4k+6$ implies $q\le2k$ and $q^{1/3}\le8$, whence $q^{4/3}\le16k$. Cubing completes both cases.

The use of a private grid for an inclusion-minimal full cover is essential. This theorem does not assert a pointwise restriction on an arbitrary covering of a finite sample.
