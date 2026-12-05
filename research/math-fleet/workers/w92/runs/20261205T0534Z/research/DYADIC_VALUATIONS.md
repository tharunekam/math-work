# An alternate sufficient condition using the power of two in a weird number

If for every $K$ there exists a weird number divisible by $2^K$, then there are infinitely many primitive weird numbers. This condition asks for arbitrary weird numbers, with no prescribed number of prime factors.

To prove it, suppose there are finitely many primitive weird numbers $w$. Every weird number has a primitive weird divisor, by taking a minimal weird divisor. Write each $w=2^a b$ with $b$ odd. The case $b=1$ is impossible because a power of two is deficient. Choose one $K$ so that $b≤2^{K+1}-1$ for every $w$ in the finite list. For each such $b>1$, the proper divisors $2^j b$ for $0≤j<K$ sum to $(2^K-1)b$. Add the powers of two in the binary expansion of $b$. These powers are at most $2^K$ and are distinct from the odd-part-$b$ divisors. This gives a sum of distinct proper divisors equal to $2^K b$. Every positive multiple of $2^K b$ is therefore pseudoperfect. A weird multiple of $2^K$ cannot contain any $w$ on the list, since $b$ is odd and coprime to $2^K$. This contradicts existence of a primitive weird divisor.

The unproved input is existence at arbitrarily high $K$. The positive-density theorem for weird multiples of an existing weird seed does not supply such seeds. For example, the weird multiples of 70 have positive density, but each has exactly one factor of two. A multiple of 70 divisible by 4 is a multiple of the pseudoperfect number $20=10+5+4+1$.

There is also an obstruction to taking the first abundant product of large primes. Put $M=2^{k+1}-1$ and let $M<p<q<2M$ be odd primes. The identity

$$pq=\frac{q+1}{2}p+\frac{p-1}{2}q+\frac{q-p}{2}$$

has nonnegative integer coefficients at most $M$. Expand these coefficients in binary to represent $pq$ using distinct divisors of the forms $2^j p$, $2^j q$, and $2^j$ for $0≤j≤k$. Adding $2^j pq$ for $0≤j<k$ produces $2^k pq$ as a sum of distinct proper divisors. Consequently any weird number of exact two-adic valuation $k$ has at most one distinct odd prime divisor in $(M,2M)$. A least odd prime at most $M$ is already excluded by the verified small-prime obstruction.

[Original density theorem, Benkoski and Erdős, p. 622](https://www.renyi.hu/~p_erdos/1974-24.pdf) · [Conditional infinitude theorem, Melfi](https://doi.org/10.1016/j.jnt.2014.07.024) · [Verified small-prime Lean source](https://github.com/tharunekam/math-work/blob/88bc184cf1a008542c3e6f38defc4fac58fe8b98/research/math-fleet/workers/w92/runs/20261205T0534Z/verification/sources/SmallPrimeObstruction.lean)

The valuation and two-prime arguments above are mathematical notes. The W92 checker records identify the individual declarations that have been formalized.
