# Counting long gaps in full modulus periods

For a squarefree integer $R$ with exactly 44 prime factors let $F(R)$ count, in one period modulo $R$, the reduced residues whose next reduced residue is at distance at least 616. For $M$ with radical $R$, a full period of length $M$ contains exactly $(M/R)F(R)$ such starts. Write $G(X)$ for the sum of this count over all $M\le X$ with exactly 44 prime factors.

Then
\[
G(X)\sim \frac{X(\log X)^{43}}{43!}
   \sum_{\substack{\omega(R)=44\\ R\text{ squarefree}}}
        \frac{F(R)}{R\prod_{p\mid R}\log p}.
\]
This positive series converges absolutely. Conditional on choosing one of the counted pairs consisting of a modulus and a gap start in its full period, the radical has a limiting distribution. Each qualifying radical receives mass proportional to its summand. In particular every fixed qualifying radical has strictly positive limiting mass.

The rank-44 support theorem gives a different sampling law when one counts each qualifying modulus only once. In that sampling, a proportion tending to one have precisely the classified forty small primes and four distinct primes at least 307. In the full-period sampling even the product of the **first 44 primes** has positive limiting mass because its known gap of length 616 qualifies. All its prime factors are below 307. Full-period sampling also gives positive mass to the entire four-large-prime family. With $D$ the classified 40-prime product, the contribution of that family to the series is exactly
\[
 \frac{48}{D\prod_{p\mid D}\log p}
 \sum_{307\le q_1<q_2<q_3<q_4}
      \prod_{i=1}^{4}\frac1{q_i\log q_i},
\]
where all four $q_i$ are primes. The factor 48 is the classified number of gap starts per radical period.

## Weight of a fixed radical

Write the distinct prime divisors of $R$ as $p_0,\ldots,p_{s-1}$ with $s\ge2$ and put $\lambda_i=\log p_i$. Remove the mandatory first power of each prime. The weight for this single radical is
\[
 B_R(T)=\sum_{\substack{a_i\ge0\\\sum_i a_i\lambda_i\le T}}
                \exp\!\left(\sum_i a_i\lambda_i\right),
 \qquad T=\log(X/R).
\]
For fixed $R$,
\[
 B_R(T)\sim
 \frac{e^T T^{s-1}}{(s-1)!\prod_i\lambda_i}.
\]
Here is an elementary proof that accounts for the prime-power rounding. Fix $a_1,\ldots,a_{s-1}$ with $u=\sum_{i>0}a_i\lambda_i\le T$. Sum the geometric series in $a_0$. After dividing by $e^T$, the contribution is
\[
 \frac{p_0}{p_0-1}
       e^{-\lambda_0\{(T-u)/\lambda_0\}}
       -\frac{1}{p_0-1}e^{u-T}.
\]
Summing first in $a_1$ as a geometric progression and counting the remaining $s-2$ exponents bounds the sum of the second terms by $O_R((1+T)^{s-2})$.

The $(s-1)$-dimensional simplex $u\le T$ contains
$T^{s-1}/((s-1)!\prod_{i>0}\lambda_i)+O_R((1+T)^{s-2})$ lattice points, by comparison with unit cubes. On these points the fractional parts $\{(T-u)/\lambda_0\}$ are equidistributed as $T\to\infty$. In any nonzero Fourier mode the sum over $a_1$ is a bounded geometric series because $\lambda_1/\lambda_0$ is irrational. There are $O_R((1+T)^{s-2})$ admissible tuples of the other exponents. The constant shift $T/\lambda_0$ only multiplies the Fourier coefficient by a number of absolute value one. The periodic integrand is Riemann integrable, with mean $(1-1/p_0)/\lambda_0$. Its product with $p_0/(p_0-1)$ yields $1/\lambda_0$, as required.

## Uniform summation

The known value $H(43)=610$ implies $F(R)\le615^{44}$. Indeed, for a start at $u$ every $p\mid R$ must divide at least one of $u+1,\ldots,u+615$. Otherwise dropping $p$ leaves 615 consecutive nonunits for a 43-prime radical. Each coordinate $u\bmod p$ has at most 615 choices, which gives the stated bound by the Chinese remainder theorem. The compulsory-prime calculation in this packet also gives $2\mid R$ whenever $F(R)>0$.

Take $p_0=2$ in the geometric sum and bound its fractional factor by one. For $R\le X$ this gives
\[
 B_R(\log(X/R))
 \le \frac{2X}{R}\prod_{p\mid R,\,p>2}
                      \left(1+\frac{\log X}{\log p}\right)
 \le \frac{2^{44}X(\log X)^{43}}
           {R\prod_{p\mid R,\,p>2}\log p}.
\]
Radicals larger than $X$ contribute zero. Partial summation from the elementary upper bound $\pi(t)\ll t/\log t$ gives $\sum_p1/(p\log p)<\infty$. Thus the normalized upper bound is summable over qualifying radicals. Dominated convergence gives the asymptotic sum, and the same argument applies to the subseries belonging to **any** set of radicals. The probability measures in the full-period experiment in fact converge in total variation, by the same summable domination for their point masses. Radicals with a prime factor above $y$ contribute $O(1/\log y)$ to the limiting measure.

The result determines the series constant and its four-large-prime summand. Evaluating the whole constant to numerical precision requires gap counts for more radicals than the forty-small-prime classification alone provides.


## The transition under fractional repetition weights

Fix a real parameter $\theta\ge0$ and sum $F(R)(M/R)^\theta$ over the same moduli, with $R=\operatorname{rad}(M)$. Denote the sum by $G_\theta(X)$. The point $\theta=1$ is an exact transition.

For every fixed $0\le\theta<1$,
\[
 G_\theta(X)\sim
 \frac{48}{6D}\prod_{p\mid D}(1-p^{\theta-1})^{-1}
 \ \frac{X(\log\log X)^3}{\log X}.
\]
The unique forty-small-prime family accounts for a proportion tending to one. Each fixed radical accounts for a proportion tending to zero.

For every fixed $\theta\ge1$,
\[
 G_\theta(X)\sim
 \frac{X^\theta(\log X)^{43}}{43!\,\theta}
 \sum_{\omega(R)=44,\ R\ {\rm squarefree}}
 \frac{F(R)}{R^\theta\prod_{p\mid R}\log p}.
\]
The normalized radical weights converge in total variation to the probability masses proportional to the summands. Both regimes count exactly the same radical-period starts. Only the exponent on the number of repeated periods changes.

For the first assertion fix the small-prime support $S=\{p\mid M:p<307\}$. There are finitely many choices. The support theorem gives $|S|\ge40$ when $F(R)>0$. Put $D_S=\prod_{p\in S}p$. Choose which of the at most four remaining prime factors have multiplicity exactly one and denote their number by $j$. Collect all additional powers of the primes of $S$ and the **complete** prime powers of the remaining repeated large factors into an integer $t$. The weight assigned to an additional small power $p^b$ in $t$ is $p^{\theta b}$. The weight assigned to a complete large power $q^e$ in $t$, with $e\ge2$, is $q^{\theta(e-1)}$.

The resulting nonnegative coefficients $a_t$ have $\sum_t a_t/t^\sigma<\infty$ for any fixed $(1+\theta)/2<\sigma<1$. The small factors give just finitely many convergent geometric series. The large prime-power sum converges since
\[
 \sum_{q\ge307}\sum_{e\ge2}q^{\theta(e-1)-e\sigma}
 =\sum_{q\ge307}\frac{q^{\theta-2\sigma}}{1-q^{\theta-\sigma}}<\infty .
\]
Products of at most four such sums suffice for an upper bound. Each $j\ge1$ supplies at most the Landau count for products of $j$ distinct primes up to $X/(D_S t)$. For $t\le\sqrt X$ this is $O(X(\log\log X)^{j-1}/(t\log X))$. For $t>\sqrt X$ the trivial bound $X/t$ and the finite $\sigma$-moment give a total $O(X^{(1+\sigma)/2})$. With $j=0$, the entire count is $O(X^\sigma)$. The uniform upper bound on $F$ applies in all cases. These estimates make all $j\le3$ contributions lower order.

In the sole leading case $j=4$, the small support is the specific $D$ found by the census, the large exponents are one and $F(R)=48$. For each fixed $D$-smooth $t$, the number of possible large-prime products is asymptotic to $X(\log\log X)^3/(6Dt\log X)$ by Landau's theorem. Excluding finitely many primes below 307 preserves the leading coefficient. The preceding small- and large-$t$ bounds justify summing this asymptotic, and the smooth Dirichlet factor at one is precisely $\prod_{p\mid D}(1-p^{\theta-1})^{-1}$. For a fixed radical and $0<\theta<1$ the total weight is $O_R(X^\theta(1+\log X)^{43})$ by geometric summation in one exponent. At $\theta=0$ the elementary bound $O_R((1+\log X)^{44})$ suffices.

For the second assertion repeat the fixed-radical calculation with $e^{\theta u}$ in place of $e^u$. The geometric prefactor and the mean of the fractional-part term now multiply to $1/(\theta\lambda_0)$. The subtracted geometric sum still saves one power of $\log X$. Summing over the powers of 2 first gives a uniform upper bound of order
\[
 C_\theta\,
 \frac{X^\theta(\log X)^{43}}{R^\theta\prod_{p\mid R,\,p>2}\log p}.
\]
The radical series converges for $\theta=1$ as shown above and is dominated by that case for every $\theta>1$. This also proves the claimed total-variation convergence. For a parameter approaching one with $X$, the [critical-window formula](critical-full-period-window.md) gives the two competing contributions.
