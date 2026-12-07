# Primitive decimal coefficients through a trillion

Let the largest prime in a putative fixed point have exponent one. Write the number as $Fq$, the code of its preceding factors as $C$, and the number of decimal digits of $q$ as $L$. Exact equality gives $(F-10)q=10C\,10^L+1$. Thus $F$ is coprime to ten, $10C<F-10\le100C$, and $\gcd(10C,F-10)=1$.

**For every such integral quotient with $F\le10^{12}$, and every $u\ge0,d\ge1$, the polynomial $C10^u X^d+1$ is irreducible over $\mathbb{Q}$.** This includes every arithmetic progression of digit lengths. The theorem concerns polynomial factorization and allows composite integer values.

Remove the trailing decimal zeros from $C$, writing $C=10^b c$ with $10\nmid c$. Let $g$ be the gcd of the multiplicities in the prime factorization of $c$. Equivalently it is the gcd of $v_2(C)-v_5(C)$ and of all $v_p(C)$ for $p\ne2,5$, up to signs. If $g=1$, the valuations of $C10^u$ again have gcd one for every $u$. Indeed a common divisor divides the outside valuations and the difference of the two decimal valuations. For a rational factor of degree $e$ of the normalized binomial, the norm identity implies that $d$ divides $e\,v_p(C10^u)$ at every prime. Bézout gives $d\mid e$. Every irreducible factor has full degree.

Two independent enumerations identify every exceptional $C$. The forward search decomposes $F=UV$, with $U$ powerful and $V$ a squarefree product of coprime singletons. Every possible $U$ has a unique representation $a^2b^3$ with squarefree $b$. If $F$ has $r$ distinct primes, its code has $C>10^r \operatorname{rad}(F)$, so $U/\operatorname{rad}(U)>10^{r+1}$. The forward search enumerates its additional singleton choices subject to this inequality, reconstructs the exact code at every node, and enforces all three arithmetic necessities above. The 72,831,871 configurations give exactly 17,666,861 eligible prefixes, reproducing both totals in the older large-cofactor search.

For the independent reverse search, a code without a prime $p\nmid10$ of multiplicity one has $C=2^i5^j a^2 b^3$, where $a,b$ are coprime to ten and $b$ is squarefree. Since $C<(F-10)/10$, there are only 1,140,489 candidate codes in this range. For each code the reverse algorithm tries every division of its decimal digits into increasing primes and positive exponents, with leading zeros excluded. It caps partial products at $\min(10^{12},100C+10)$, then checks the same exact conditions. The independent lists coincide at all 96 pairs $(F,C)$ without a simple prime. Of these 96, 92 still have primitive valuation vectors. The four remaining cases cannot supply any integral quotient.

| $F$ | $C$ | $m\mid F-10$ | $h$ | $y$ | $y^h\bmod m$ |
|--:|--:|--:|--:|--:|--:|
|729|36|719|359|717|718|
|918632417|17173512|11|2|3|9|
|2758245361|29218112|919415117|229853779|423839282|696484809|
|138902663089|3877292411|302620181|60524036|97585635|24417926|

Each row verifies $10Cy=-1\bmod m$ and $10^h=1\bmod m$, whereas $y^h\ne1\bmod m$. An integral quotient would require $10^L=y\bmod m$, a contradiction. These modular certificates do not require a primality assertion about $m$.

Run `node trillion-census.mjs` to reproduce both original enumerations, compare their complete exceptional sets, and validate the four modular certificates.
