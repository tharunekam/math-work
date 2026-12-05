# Explicit progressions missing all sufficiently close prime summands

In the previously certified even and odd residue classes, respectively, at least 55.5002599% and 51.2607332% of the inputs in the lower-limit sense have **no** admissible prime summand $p$ with
$$ n-p\le\exp(\sqrt{\log n}). $$
Increasing the cutoff to $\exp(\sqrt{2\log n})$ still leaves respective lower proportions 11.0005198% and 2.5214664%. The proportions are taken inside the specified progression in dyadic intervals $[X,2X]$ as $X\to\infty$.

Fix a modulus $M$, a residue $b$, and a common period $T$ for the arithmetic conditions on the indices. Let $C$ count the admissible pairs modulo $T$ for which $b-F_s-F_t^2$ is a unit modulo $M$. Put $\kappa=(C/T^2)M/(2\varphi(M)(\log\phi)^2)$, with $\phi=(1+\sqrt5)/2$. For a cutoff $R\to\infty$ with $R=o(X)$, the number of eligible *ordered* pairs below the cutoff, satisfying the unit condition, is
$$ (C/T^2)(\log R)^2/(2(\log\phi)^2)+O_M(\log R). $$
Indeed the two index bounds have that leading product, and imposing the sum cutoff affects only a bounded number of boundary rows and columns. Counting full periodic blocks has the same $O_M(\log R)$ boundary error.

For each pair, the shifted interval has $(1+o(1))X/(\varphi(M)\log X)$ primes in the required reduced class, uniformly over all $u=F_s+F_t^2\le R$. This is the ordinary fixed-modulus prime number theorem at the two endpoints, which are asymptotic to $X$ and $2X$ uniformly. Nonunit classes contribute nothing once $X-R$ exceeds every prime factor of $M$. After division by the number of inputs in the progression the mean ordered near-witness count is $(\kappa+o(1))(\log R)^2/\log X$. For $R=\exp(a\sqrt{\log n})$ with varying $n\in[X,2X]$, squeeze the count between the two fixed endpoint cutoffs. Their logarithms have ratio tending to one. The mean tends to $\kappa a^2$. Existence of even one such prime contributes at least one to this count, giving lower-limit proportion at least $\max(0,1-\kappa a^2)$ with none.

The checked upper coefficients are 0.444997401 for the even class and 0.487392668 for the odd one. Substituting $a=1,\sqrt2$ gives the displayed percentages. Each is still a supported progression. The condition proved here concerns the entire near-prime band; the original conjecture permits larger deficits. [Coordinates, coefficient derivation and 259-prime certificates](../local-moment/multi-period/LOW-MEANS.md) · [Unrestricted critical-scale population theorem](CRITICAL-PRIME-DEFICIT.md)
