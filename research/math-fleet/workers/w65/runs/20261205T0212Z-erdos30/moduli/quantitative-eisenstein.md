# A growing lower bound for defects at prime sizes congruent to 2 modulo 3

Let $K$ be prime, $K\equiv2\pmod3$, and put $M=K(K-1)+1$. For a Sidon ruler with $K$ marks and diameter strictly below $M$, let $r$ count the pairs $\{t,M-t\}$ for which both positive differences occur. Uniformly for real $X$ large and integers $0\le R\le\log X$, the number of such primes $X<K\le2X$ for which **some** ruler has $r\le R$ is

$$
\ll (1+R)\,X/(\log X)^{3/2}.
$$

Consequently, if $f(t)=o(\sqrt{\log t})$ is nonnegative, then for relative density one of these primes **every** such ruler has $r>f(K)$. The relevant rulers exist at each prime size by the Bose construction in the predecessor's note. The estimate concerns modular defects. It does not give the diameter estimate required for the Erdős 30 root.

## Reduction to shifted norms

The exact identity in eisenstein-defects.md gives an integer $j$, with $|j|\le r$, for which $K-1+3j=u^2-uv+v^2$. For any prime $p\equiv2\pmod3$, divisibility of this norm by $p$ forces $p\mid u,v$. For odd $p$, a nontrivial root of $t^2-t+1$ would give an element of order three after changing sign. The assertion for $p=2$ follows by reduction of the four pairs. Repeated division shows every inert prime in a positive norm has even valuation.

Write $a=1-3j$, which is never zero. In the dyadic interval above, $K-a>0$. Factor $K-a=d^2v$ by taking all the inert prime factors into $d^2$, with their full even exponents. Then $v\ge1$ has no prime divisor congruent to 2 modulo 3. It suffices to count primes of the form $a+d^2v$ with this necessary condition.

## Uniform large-sieve estimate

Put $D=(\log X)^3$. For fixed $a$, the number of candidates with $d>D$ is at most

$$
\sum_{D<d\le\sqrt{3X}}(X/d^2+1)\ll X/D+\sqrt X.
$$

For $d\le D$ put $L=3X/d^2$, $Q=\sqrt L$ and $z=L^{1/20}$. In an interval for $v$ of length at most $L$, sieve with primes $3\le p<z$ not dividing $ad$. For each such prime remove the residue $-a/d^2\pmod p$ since $K>X>z$ is prime. Also remove zero when $p\equiv2\pmod3$. These two residues are distinct. Write $\rho(p)$ for the number removed and set it to zero for all other primes. Define the multiplicative squarefree weights $g(p)=\rho(p)/(p-\rho(p))$.

The large-sieve inequality for excluded residue classes bounds the number remaining by $(L+Q^2)/\sum_{b\le Q}g(b)$, summing over squarefree products of the sieving primes. The truncated denominator is at least half of $\prod_{p<z}(1+g(p))$ for all sufficiently large $X$, uniformly in $a,d$. Indeed normalize the full product to a probability distribution on squarefree $b$. Each prime is included with probability $\rho(p)/p$. The expectation of $\log b$ is at most $2\sum_{p<z}(\log p)/p=(2+o(1))\log z$, less than $\frac12\log Q$. Apply Markov's inequality. Here $\log L\asymp\log X$ uniformly since $d\le D$.

At all primes $p\ge3$ the ideal product of surviving proportions is $\ll (\log z)^{-3/2}$. The first factor is the ordinary Mertens product. At inert primes there is a second factor $(1-2/p)/(1-1/p)$, equivalent in product up to positive constants to $1-1/p$, since their ratio differs from one by $O(1/p^2)$. Mertens' theorem for the progression 2 modulo 3 supplies the extra exponent one half. Omitting primes dividing $ad$ costs at most

$$
F(|a|)F(d),\qquad F(n)=\prod_{p\mid n}(1+6/p).
$$

Indeed $(1-2/p)^{-1}\le1+6/p$ for $p\ge3$. The dyadic count for fixed $a,d$ is therefore $\ll F(|a|)F(d)X/(d^2(\log X)^{3/2})$. The sum of $F(d)/d^2$ converges by its Euler product. Combining the two ranges gives for fixed shift

$$
\ll F(|a|)X/(\log X)^{3/2}+X/(\log X)^3+\sqrt X.
$$

Finally $\sum_{|j|\le R}F(|1-3j|)\ll R+1$. Expand $F(n)=\sum_{b\mid n}\mu^2(b)6^{\omega(b)}/b$. Only $b\le3R+1$ coprime to 3 occur. For each such $b$, the shifts run in one residue class, with $O((R+1)/b)$ representatives. The remaining sum $\sum_b\mu^2(b)6^{\omega(b)}/b^2$ converges. Taking the union over shifts proves the uniform bound. The density conclusion follows from the prime number theorem modulo 3 on dyadic intervals and summation of those intervals. For general $f$, take the maximum over each dyadic interval before applying the bound.

## References

Tomohiro Yamada, *On the divisibility of odd perfect numbers, quasiperfect numbers and amicable numbers by a high power of a prime*, Integers 20 (2020), A91, Lemma 1. https://math.colgate.edu/~integers/u91/u91.pdf

Kenneth S. Williams, *Mertens' Theorem for Arithmetic Progressions*, Journal of Number Theory 6 (1974), 353–359, Theorem 1. https://people.math.carleton.ca/~williams/papers/pdf/057.pdf
