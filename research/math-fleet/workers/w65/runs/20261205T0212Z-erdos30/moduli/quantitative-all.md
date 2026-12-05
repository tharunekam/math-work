# A growing defect threshold for all prime cardinalities

Let $f$ be nonnegative with $\log(2+f(t))=o(\log\log t)$. For relative density one among all primes $K$, every $K$-mark integer Sidon ruler of diameter below $M=K(K-1)+1$ has more than $f(K)$ doubled antipodal classes. This permits, for example, $f(t)=\exp(\sqrt{\log\log t})$ for large $t$. At these prime sizes the condition on the diameter is nonvacuous by the Singer crop in seventh-character.md.

The same density-zero exceptional set conclusion holds relative to all positive integers, where existence is left open at each composite size. For primes congruent to 2 modulo 3, quantitative-eisenstein.md gives the stronger threshold $o(\sqrt{\log K})$.

## Uniform count at one fixed character order

Fix a prime $p\equiv1\bmod6$. We count exceptions among prime $K\in(X,2X]$ with $p\mid M$. Put $R=\lceil\sup_{X<n\le2X,\, n\in\mathbb N} f(n)\rceil$, so $(2+R)^{O_p(1)}=(\log X)^{o(1)}$. A putative ruler with at most $R$ defects gives in $\mathbb Z[\zeta_p]$ the equality $x\overline{x}=K-1+\beta$. Here $\beta$ is a sum of at most $R$ added and the same number of subtracted terms $\zeta_p^d+\zeta_p^{-d}$. These terms depend only on $d\bmod p$. Thus there are at most $(2R+1)^p$ possible coefficient vectors. In every case the balanced correction maps to zero under $\zeta_p\mapsto1\bmod p$, proving $\beta\ne1$. Each conjugate of $\beta$ has absolute value at most $4R$. In particular the absolute field norm of $1-\beta$ in $\mathbb Q(\zeta_p)$ is a nonzero integer at most $(1+4R)^{p-1}$.

Write $Y=(\log X)^3$, $z=X^{1/20}$. Fix one such $\beta$. At every prime $Y<\ell<z$ with $\ell\equiv-1\bmod p$, $1-\beta$ is a unit modulo $\ell$ for all sufficiently large $X$. Indeed its nonzero norm has absolute value less than $Y$, uniformly across the coefficient vectors for this fixed $p$.

Choose a single primitive $p$th root in the field of $\ell^2$ elements. Its trace, the sum of this root and its inverse, belongs to the prime field. As explained in seventh-character.md, this trace lifts to a root $T$ of the real cyclotomic polynomial modulo $\ell^2$. Evaluation at $T$ gives an ordinary residue $\beta_\ell\bmod\ell^2$ for the real element $\beta$. Its reduction modulo $\ell$ differs from 1. In the free quadratic algebra over $\mathbb Z/\ell^2$ used there, reduction modulo $\ell$ is a field, and conjugation is Frobenius on that field. Thus if $\ell\mid K-1+\beta_\ell$, then $x$ and $\bar x$ both reduce to zero. Their product vanishes modulo $\ell^2$. This forces a *single* class $K\equiv 1-\beta_\ell\bmod\ell^2$ whenever $K$ belongs to its reduction modulo $\ell$.

The union over these auxiliary primes of all their exceptional square classes has size at most
$$
\sum_{Y<\ell<z}(X/\ell^2+1)\ll X/Y+z.
$$
For candidates outside this union, primality removes zero modulo every prime below $z$, and each auxiliary prime removes the additional nonzero residue $1-\beta_\ell\bmod\ell$. These conditions are imposed even if the sieve discards the original congruence on $K$.

Use the same excluded-residue large sieve and Markov truncation argument as in quantitative-eisenstein.md, with $L=X+1$, $Q=\sqrt L$. Each prime removes at most two classes. The count of remaining primes is at most a constant times $X$ times the product of the surviving proportions. The first sieve class gives a factor $O(1/\log X)$. Each auxiliary prime contributes an extra factor $(1-2/\ell)/(1-1/\ell)$. Mertens' theorem in the fixed progression $-1\bmod p$ bounds their product by
$$
O_p\!\left( \left(\frac{\log Y}{\log X}\right)^{1/(p-1)}\right).
$$
The proof uses only the number of excluded classes and their distinctness, so its constants are uniform over $\beta$. Adding the square exceptions and multiplying by the number of profiles gives
$$
\ll_p (2R+1)^p \left[\frac{X}{\log X}
 \left(\frac{\log Y}{\log X}\right)^{1/(p-1)}
 +X/Y+z\right]=o_p(X/\log X).
$$
If $K$ ranges over all integers, omit the primality sieve class. The same proof gives $o_p(X)$ exceptions. The factor from the auxiliary primes alone has the same exponent.

## Removal of the fixed prime divisor condition

For any fixed finite set $P$ of primes $p\equiv1\bmod6$, the union of the exceptional sets just counted contributes $o_P(X/\log X)$ primes. The other possible exceptions avoid both roots of $K^2-K+1$ modulo each $p\in P$. By the Chinese remainder theorem and the prime number theorem in a fixed progression, the latter primes have limiting relative frequency $\prod_{p\in P}(1-2/(p-1))$ in dyadic intervals. The reciprocal primes in this progression have divergent sum, so that product can be made arbitrarily small. This proves the asserted unconditioned dyadic density and hence the ordinary relative density among primes. For positive integers the corresponding fixed product is $\prod_{p\in P}(1-2/p)$ and also tends to zero.

This is a sieve estimate for the number of modular collisions. A lower bound for that number alone does not provide the required uniform estimate for the length of an extremal ruler. The actual sum-collision identity and an example with many collisions and a long empty arc are in defect-gap.md.

## Sources

Kenneth S. Williams, *Mertens' Theorem for Arithmetic Progressions*, Theorem 1. https://people.math.carleton.ca/~williams/papers/pdf/057.pdf

Tomohiro Yamada, *On the divisibility of odd perfect numbers, quasiperfect numbers and amicable numbers by a high power of a prime*, Lemma 1. https://math.colgate.edu/~integers/u91/u91.pdf
