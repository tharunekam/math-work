# Exact distribution criteria for the full family of limits

For an admissible signed integer c, let D_c(n) be the registered least modulus. The following are equivalent.

1. For every fixed c≡±3 modulo 8, D_c(n)/n tends to 4.
2. All three of the following arithmetic statements hold.
   * There are finitely many Fermat primes.
   * The safe primes (p=2q+1 with p and q prime) are infinite and their consecutive ratios tend to 1.
   * For each fixed c≡±3 modulo 8, there are only finitely many primes p of the form 3·2ᵃ+1 with a≥2 and Legendre symbol (c/p)=−1.

Under these conditions the primality part of the original conjecture also holds for all sufficiently large n **uniformly** over every |c|≤n in the required residue classes. The finite primality calculation through 10^100 on this branch is unconditional. A proof that any finite exceptional range is bounded by this numerical cutoff would require additional information.

## Necessity

Base three gives the first two requirements by the separate base-three equivalence. For any fixed admissible c, suppose there are infinitely many primes in the third bullet for which c is a quadratic nonresidue. At each such prime write p−1=3·2ᵃ. Its multiplicative order t contains the full factor 2ᵃ, by Euler's criterion. Triangular exponents are distinct modulo 2ᵃ for the first 2ᵃ positions, hence they are also distinct modulo t in that prefix. With n=2ᵃ this gives D_c(n)≤p=3n+1. An unbounded sequence of such n contradicts the prescribed limit 4.

## Sufficiency

Use the order formula and all composite and nonunit exclusions in safe-and-fermat-prime-equivalence.md. With n≥1024 and n≥|c|, any least modulus m<6n−6 must be prime. Any safe prime p≥4n−1 distinguishes the prefix for every admissible |c|≤n. Indeed c mod p is neither 0 nor ±1, and q divides its order. A safe prime with p=(4+o(1))n above 4n−1 always exists under the gap assumption. Eventually p<6n−6. This proves the uniform primality claim and bounds limsup D_c(n)/n by 4.

It remains to bound the liminf for each fixed c. Write m=p large prime, p−1=2ᵃb with b odd. The prefix capacity of an odd composite b with a=1, or any b≥5 with a≥2, is at most p/5+2, by the odd-divisor formula in the base-three paper. Its proof in those cases uses only that the order divides p−1, hence applies to every c. Primes with b=1 are the finitely many Fermat primes. For a≥2 and b=3, apart from finitely many exceptional primes the fixed c is a quadratic residue. Its order divides 3·2^(a−1), whose capacity is at most 2^(a−1)+1=(p−1)/6+1. The excluded primes dividing c itself form a finite set. These bounds preclude m=(4+o(1))n or smaller in all the nonsafe cases, as the available safe modulus is eventually below 5n−10.

The remaining possibility is a safe prime p=2q+1. For p>|c|+1 the order of c is q or 2q. For q≥5 the respective capacities are (q+1)/2 and (q+3)/2 by the exact formula. Thus the least modulus satisfies 4n−5≤m≤(4+o(1))n, proving convergence. In fact for large n it equals the least safe p with (p+1)/4≥n if c is a residue at p, or (p+5)/4≥n if c is a nonresidue at p.

The three distribution requirements are unproved here. The equivalence settles the relation between the registered limits and the exceptional prime families, leaving their truth and the full root verdict open.
