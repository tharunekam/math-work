# Counting long gaps in full modulus periods

For a squarefree integer $R$ with exactly 44 prime factors let $F(R)$ count, in one period modulo $R$, the reduced residues whose next reduced residue is at distance at least 616. For $M$ with radical $R$, a full period of length $M$ contains exactly $(M/R)F(R)$ such starts. Write $G(X)$ for the sum of this count over all $M\le X$ with exactly 44 prime factors.

Then
\[
G(X)\sim \frac{X(\log X)^{43}}{43!}
   \sum_{\substack{\omega(R)=44\\ R\text{ squarefree}}}
        \frac{F(R)}{R\prod_{p\mid R}\log p}.
\]
This positive series converges absolutely. Conditional on choosing one of the counted pairs consisting of a modulus and a gap start in its full period, the radical has a limiting distribution. Each qualifying radical receives mass proportional to its summand. In particular every fixed qualifying radical has strictly positive limiting mass.

The rank-44 support theorem gives a different sampling law when one counts each qualifying modulus only once. In that sampling, a proportion tending to one have precisely the classified forty small primes and four distinct primes at least 307. In the full-period sampling even the product of the **first 44 primes** has positive limiting mass: its known gap of length 616 qualifies, and all its prime factors are below 307. Full-period sampling also gives positive mass to the entire four-large-prime family. With $D$ the classified 40-prime product, the contribution of that family to the series is exactly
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
The sum of the second terms is $O_R((1+T)^{s-2})$: sum first in $a_1$ as a geometric progression and count the remaining $s-2$ exponents.

The $(s-1)$-dimensional simplex $u\le T$ contains
$T^{s-1}/((s-1)!\prod_{i>0}\lambda_i)+O_R((1+T)^{s-2})$ lattice points, by comparison with unit cubes. On these points the fractional parts $\{(T-u)/\lambda_0\}$ are equidistributed as $T\to\infty$. In any nonzero Fourier mode the sum over $a_1$ is a bounded geometric series because $\lambda_1/\lambda_0$ is irrational. There are $O_R((1+T)^{s-2})$ admissible tuples of the other exponents. The constant shift $T/\lambda_0$ only multiplies the Fourier coefficient by a number of absolute value one. The periodic integrand is Riemann integrable, with mean $(1-1/p_0)/\lambda_0$. Its product with $p_0/(p_0-1)$ yields $1/\lambda_0$, as required.

## Uniform summation

The known value $H(43)=610$ implies $F(R)\le615^{44}$. Indeed, for a start at $u$ every $p\mid R$ must divide at least one of $u+1,\ldots,u+615$. Otherwise dropping $p$ leaves 615 consecutive nonunits for a 43-prime radical. Each coordinate $u\bmod p$ has at most 615 choices; the Chinese remainder theorem counts the starts. The compulsory-prime calculation in this packet also gives $2\mid R$ whenever $F(R)>0$.

Take $p_0=2$ in the geometric sum and bound its fractional factor by one. For $R\le X$ this gives
\[
 B_R(\log(X/R))
 \le \frac{2X}{R}\prod_{p\mid R,\,p>2}
                      \left(1+\frac{\log X}{\log p}\right)
 \le \frac{2^{44}X(\log X)^{43}}
           {R\prod_{p\mid R,\,p>2}\log p}.
\]
Radicals larger than $X$ contribute zero. The right side after normalization is summable over qualifying radicals: $\sum_p1/(p\log p)$ converges by partial summation from the elementary upper bound $\pi(t)\ll t/\log t$. Dominated convergence gives the asymptotic sum, and the same argument applies to the subseries belonging to **any** set of radicals. The probability measures in the full-period experiment in fact converge in total variation, by the same summable domination for their point masses. Radicals with a prime factor above $y$ contribute $O(1/\log y)$ to the limiting measure.

The result determines the series constant and its four-large-prime summand. Evaluating the whole constant to numerical precision requires gap counts for more radicals than the forty-small-prime classification alone provides.
