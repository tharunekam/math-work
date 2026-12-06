# A smooth multiplier propagates the cyclotomic obstruction through all valuations

Assume the registered limit assertion for every fixed admissible signed base. Consider primes p=3·2^a+1 as a tends to infinity. The preceding exponent sieve shows a is eventually divisible by the stated finite seed and that its valuations at 2,3,5,7,11,13,19,23,29 tend to infinity. We prove the same conclusion at 17,31,37,41,43,47,53,59,61,67,71 and 73. This covers every prime through 73. All statements of eventuality include the case that there are only finitely many such p.

For any fixed odd T, the Jacobi symbol (p/T) eventually equals one. Indeed sufficiently large p are 1 modulo 8. For an odd prime r, use base r if r≡±3 modulo 8, or bases 3r and 3 otherwise. The necessary nonresidue-prime condition in the parent manuscript and reciprocity give (p/r)=1 eventually. Finitely many prime factors give the assertion for T.

Fix one listed prime ℓ. It divides the finite seed. Suppose there are infinitely many p for which v_ℓ(a)=e, some fixed e≥1. Pass to a subsequence on which b=a/ℓ^e has a fixed nonzero residue modulo ℓ. We need a fixed guaranteed divisor k of b with k≡−b modulo ℓ. Put X=2^(ℓ^e k), h=b/k and T=1+X+⋯+X^(ℓ−1). Then h≡−1 modulo ℓ and X^ℓ≡1 modulo T, giving pX≡X+3 modulo T. Since X is a power of 2 divisible by 8 and T≡1 modulo 8, its Jacobi symbol with denominator T is 1. Quadratic reciprocity gives

    (p/T) = (T/(X+3)) = (H/(X+3))
          = (−1)^((H−1)/2) · ((X+3)/H),     H=(3^ℓ+1)/4.

Here T evaluated at X≡−3 modulo X+3 is H. A value of −1 contradicts the eventual square condition for this fixed T. It remains to provide the divisor for every e and every nonzero class.

The certificate supplies an integer L with 2^L=1 modulo H. Write L=ℓ^α M, ℓ coprime to M, and E=max(1,α). It supplies a stride s and a positive integer v, represented as a product of powers of primes with already unbounded exponent valuations, satisfying ℓ^s v=1 modulo M. All prime factors of v differ from ℓ. For e<E it supplies an explicit divisor k₀ of the seed in each nonzero class, giving symbol −1 directly. For e≥E write e=j+ms with E≤j<E+s. For every nonzero class it supplies a k₀ with the required sign at j. Take k=k₀v^m. This is eventually a divisor of b, since k₀ divides the seed and any fixed power of each prime in v eventually divides a. Multiplication by v^m permutes the nonzero classes modulo ℓ. Thus we can choose k≡−b. Finally ℓ^e k≡ℓ^j k₀ modulo M and both sides are 0 modulo ℓ^α, so X is identical modulo H to the checked value. This proves the sign for every valuation. Each fixed valuation occurs only finitely often, proving the asserted divergence.

The independent verifier checks modular powers, the correction, the residue classes and every necessary Jacobi sign directly. The discovery routine used Smith normal form on discrete logarithms in the unit groups modulo prime powers dividing M. Neither those logarithms nor primality claims about factors of H enter the verifier. The conclusion is a necessary condition for the registered limits. Neither safe-prime density nor finiteness of the Fermat primes follows from this calculation.
