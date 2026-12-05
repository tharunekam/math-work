# Removing large factors from the centred displacement

For a positive squarefree primorial P and an integer centre c, put K=P/gcd(P,c). An interval around c containing either c−K or c+K contains an integer coprime to P. The existing R4 reduction for Erdős 687(iii) uses this displacement. The following refinement permits several primes of K to be omitted at once.

**Lemma.** Let F be a set of prime factors of K, let d=K/∏_{p∈F}p, and choose a finite set T of signed nonzero integers. Suppose the prime factors of each |t|, t∈T, divide d. For each p∈F let M_p be the largest number of elements of T in any one residue class modulo p. At least |T|−∑_{p∈F} M_p of the integers c+dt, t∈T, are coprime to P.

Indeed any prime of P dividing c divides none of d and t, so it cannot divide c+dt. Any prime of d does not divide c, and also misses c+dt. For the remaining primes p∈F, d is invertible modulo p. Hence p excludes exactly one residue class of multipliers, containing at most M_p members of T. Taking the union proves the bound. Distinct multipliers give distinct integers, since d is positive.

1. If q is any odd prime factor of K, take F={q} and T={−1,1}. At least one of c−K/q and c+K/q is coprime to P. This improves the radius required for a *two-sided* interval by a factor q. A one-sided interval containing only one of these two sites need not contain a unit at that site.
2. Suppose r<p<q are odd prime factors of K. Take F={p,q}, d=K/(pq) and T={−r,−1,1,r}. Each of p,q distinguishes the four multipliers: their nonzero absolute differences lie in {2,2r,r−1,r+1}; neither prime divides any such difference. At least two of the four sites are coprime to P. The sufficient two-sided radius rK/(pq) is smaller than K/q by the factor p/r.
3. More generally let r divide d and take T={±r^j : 0≤j≤m}, with r≥2. If every omitted prime exceeds 2r^m, then each excludes at most one multiplier. When |F|<2(m+1) there is a coprime site within d r^m of c. This case also works if pairwise distinctness of the multipliers is checked directly modulo each omitted prime, allowing smaller primes.

For the interval [b+1,b+H], a chosen centre c can be used when the candidate sites being counted lie inside the interval. An equivalent implementation discards the multipliers outside the interval before computing the M_p. This gives a deterministic test even close to an endpoint.

**Remaining estimate.** To establish the prize theorem by this route one would need to find a centre and enough admissible multipliers in *every* interval of length C(ε)x^(1+ε), or prove a complementary argument for all intervals missed by these centres. Neither the counting lemma nor the finite tests establish that assertion. This note is a paper result and asserts no priority for the elementary sieve argument.
