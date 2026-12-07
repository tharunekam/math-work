# A two-exponent criterion at every larger dyadic multiplier

Let u=2ˢ with s≥4, ℓ an odd prime, k=uℓ, and N=k⁴+1 composite. Suppose ℓ³>u⁴ and 512ℓ²>u⁴. For any integer base a≥2, put h=u/2 and Q=1+aʰ+⋯+a^((ℓ−1)h). Then

    a^(k⁴) ≡ 1 (mod N)   if and only if   gcd(N,a^(u⁴)−1) · gcd(N,Q) = N.

The two gcds are relatively prime. Each prime power in a passing modulus divides either the fixed integer a^(u⁴)−1 or the variable quotient Q. In particular the order divides u⁴ℓ under these polynomial-size hypotheses on ℓ.

To see this, every p dividing N is odd and has 8|(p−1), since k has order exactly eight modulo p. If ℓ|(p−1), then v₂(p−1)<s. Otherwise p≡1 mod k, and its proper companion N/p is also 1 mod k. The established shifted-factor inequality ℓ⁷≤k⁴ contradicts ℓ³>u⁴. Also ℓ² cannot divide p−1. If it did, write the proper factors as 1+8ℓ²b and 1+8ℓ²c. Expansion gives b+c=8ℓ²(u⁴/64−bc). The positive integer b+c is at most bc+1≤u⁴/64. This gives 512ℓ²≤u⁴, contrary to hypothesis. [Shifted-factor inequality](../../../research/vieta-largest-prime.md)

For a passing base and pᵉ exactly dividing N the local order t divides both k⁴ and pᵉ⁻¹(p−1). Since p does not divide k, the possible prime factors of t are 2 and ℓ, with exponents at most their valuations in p−1. If ℓ does not divide t, then t divides u⁴. If it does, the preceding bounds give t|hℓ and t does not divide h. This places pᵉ in the first gcd or in Q: in the second case p cannot divide aʰ−1, since the local order modulo p has the same ℓ-part as t. Conversely both a^(u⁴)−1 and Q divide a^(k⁴)−1. A common prime p|N of those two integers would give aʰ≡1 mod p, using gcd(u⁴,hℓ)=h, followed by Q≡ℓ mod p. This contradicts p≠ℓ. The coprime gcds prove sufficiency including repeated prime factors.

## Sixteen times a prime in base three

For u=16, **the displayed criterion in base a=3 holds for every odd prime ℓ for which N is composite.** All ℓ≥41 meet the two bounds. The finite cases below 41 have been trial-factored completely and checked against both conditions. The three prime values of N at ℓ=3,5,17 belong outside the composite hypothesis. In particular, setting D=gcd(N,3⁶⁵⁵³⁶−1), every composite witness either has D>1 or its order is exactly 8ℓ. If D>1 at a passing modulus then ℓ divides D−1, since all prime factors on the quotient side are 1 modulo ℓ. Thus the exceptional primes ℓ in this alternative belong to an effectively finite fixed set.

When D=1 and the composite passes, it splits into the **two nontrivial coprime factors**

    gcd(N,3^(4ℓ)−1) ≡ 25 (mod 48),     gcd(N,3^(4ℓ)+1) ≡ 41 (mod 48).

Both are 1 modulo ℓ. In fact each p|N now has ℓ|ord_p(3), v₂(p−1)=3 and p≡9 mod 16. The number of prime factors counted with multiplicities is even, since N≡1 mod 16. As ℓ≠3, N≡2 mod 3 and the number of factors 2 modulo 3 is odd. The number 1 modulo 3 is therefore odd as well. By quadratic reciprocity (3/p)=(p/3). In the first class the 2-part of the order divides 4, and in the other class it is exactly 8. The local orders at pᵉ equal those at p because p does not divide k⁴. The two classes are consequently separated by 3^(4ℓ)−1 and 3^(4ℓ)+1. Their prime residues modulo 48 are 25 and 41, respectively. Both classes occur with odd total multiplicity and both residues square to one modulo 48. This proves the claimed residues and the exact global order.

The computation also checks the criterion at larger dyadic multipliers against direct modular exponentiation, with an always-passing and an always-failing control at each composite tested. These checks supplement the proof for unbounded ℓ. Neither alternative currently supplies a witness or rules out all such primes for the registered problem.

The [subsequent shifted-factor classification](../../../research/one-odd-prime/theorem.md) excludes the variable-order alternative for all sixteen-times-prime composite witnesses.
