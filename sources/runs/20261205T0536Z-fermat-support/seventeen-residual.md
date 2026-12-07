# Elimination of the residual support {2,7,17}

**Theorem.** No positive integer m satisfies both 4φ(m)=3m+1 and supp(4φ(m))={2,7,17}. Together with the companion seventeen-support.md this excludes every exact support {2,17,r} with r an odd prime distinct from 5 and 17.

Write N=3m+1=2^T 17^b 7^c and X=(T,b,c). The preceding exact Euler bound supplies a squarefree divisor D=5·29·113·137 of m, along with 4|T,c, 16|b and T≡b≡2c (mod 7). Hence

    3/4 < φ(m)/m ≤ 3/4 + 1/(4D).

The proof below uses this interval at every subsequent stage. The executable seventeen-residual-certificate.py uses only Python's standard library, with all bounds and endpoint comparisons represented as rational numbers. It proves a local exclusion for the defect-one equation. There is no inference for other supports, other defects or the differentiability of the Erdős distribution.

## The prime list and the Euler-product bound

If p|m then p∉{2,3,7,17} and p−1=2^a17^j7^k with a≥1, j,k≥0. Form the list P of all such primes with p−1≤10^7, allowing every candidate regardless of whether it actually divides m. There are 38. The full geometric sum of reciprocals of d=2^a17^j7^k is 119/96. Subtracting 1/d for every d≤10^7, prime successor or otherwise, leaves

    R = 19706850010171 / 4203818934475948032.

This positive rational bounds ∑_{p|m, p−1>10^7} 1/p. Therefore the product of unlisted Euler factors is between 1−R and 1. Once the primes of P have been separated into required, excluded, and undecided sets, multiply the required Euler factors to get U. Any remaining product is at most U and at least U(1−R) times the product of every undecided factor. This gives valid bounds also when some listed primes are mutually incompatible. The certificate branches on including or omitting individual undecided primes, retaining only intervals meeting the displayed target interval.

Applying these bounds with the four known divisors and excluding both 197 and 239 gives an empty interval intersection. Thus at least one of 197 and 239 divides m. At 197, 2 is a primitive root and the three logarithms of (2,17,7) are (1,159,146). At 239, 7 is a primitive root and the three logarithms are (66,52,1). In either case the dot product with X is zero modulo 7. Substituting X≡(2c,2c,c) gives respectively 18c or 13c modulo 7. Therefore 7|c and 7|T,b also. Consequently 28 divides every component of X.

## Modular tests that can force a prime into m

For any auxiliary prime p coprime to 2·17·7, choose a primitive root g modulo p and take the logarithms h0,h1,h2 of 2,17,7. Divide those logarithms and p−1 by their common gcd, obtaining coefficients h and modulus K. Then p|N−1 if and only if h·X≡0 (mod K). This follows by raising g to the indicated linear combination. The certificate factors p−1, checks the primitive-root criterion, computes the three logarithms by baby-step giant-step, and verifies each power.

Suppose X modulo an integer A is constrained to a residue x. If h·x is nonzero modulo gcd(K,A), p cannot divide N−1. Conversely, if K|A and the whole test vanishes modulo K then p must divide N−1. Several coprime moduli A can be combined: a failed component rules out p, and vanishing on every component forces it whenever K divides their product. Homogeneous tests modulo 17 depend only on the direction of x when x≠0. For p>3, the equation 3m=N−1 turns each forced or excluded divisor of N−1 into the same conclusion for m.

In addition to P, test p=2381. It is prime and 2381−1=2²·5·7·17 is not supported on {2,7,17}. Thus it cannot divide m. Its reduced modulus K is 476=28·17. In particular, if X≡0 modulo 17 then 2381 divides N−1 by the already proved divisibility by 28, excluding this residue.

## Exact enumeration

1. Take X≡0 (mod 28) and enumerate zero plus every nonzero projective direction modulo 17. Represent a direction by its vector with first nonzero coordinate equal to 1. Apply the preceding modular tests at P and 2381. Retain all four original mandatory prime factors. In each possible direction, branch on the remaining undecided primes through 353 and bound the remaining product. Exactly one direction survives, proportional to (1,15,4). Its compulsory factors, including those forced by the interval test, are 5,29,113,137,197,239,257.
2. Enumerate X modulo 256 with X_1 and X_3 divisible by 4 and X_2 divisible by 16. Independently enumerate X modulo 49 with every coordinate divisible by 7. For each modulus, discard any residue that excludes a compulsory factor, then identify residues giving the same set of failed divisibility tests on P and 2381. This gives 40 distinct sets for 256 and 8 for 49. This identification loses no information for the tests being applied: their only outputs are membership in these failed sets, and K|A is fixed for each prime and each modulus.
3. Combine each of the 320 pairs with the surviving direction modulo 17. For each pair apply exclusions and force every prime whose K divides 256·49·17 and whose projected tests all vanish. Retain the seven known divisors. An exact branch enumeration of the remaining primes of P leaves zero possible intervals.

Every exponent triple giving a solution would survive a residue class at each stage. Every prime factor outside P was included in the rigorous tail bound. This proves the theorem for unbounded positive exponents.
