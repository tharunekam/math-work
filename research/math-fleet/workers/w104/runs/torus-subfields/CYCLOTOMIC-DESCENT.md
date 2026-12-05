# Least-counterexample descent to a cyclotomic inverse twist

Let n be the least even degree at least twelve with a nonclassical four-uniform unit power. Suppose 8 divides n, n≥32, and either 16 divides n or n/8 is composite. Then **n < 8φ(n)+24**. If the number of distinct primes dividing n is even, **n < 8φ(n)+16**. In particular, no positive multiple of 12870579069362691631596338216520 can be the first failure. This is a strong-induction restriction on a least failure. A failure at one of these multiples would force a smaller counterexample.

## Synchronizing the restrictions

For each prime p dividing n, the maximal proper subfield of degree n/p is even. Restricting the power to that subfield preserves the upper bound four. The four inputs in GF(4) already attain four, since any unit exponent there is identity or squaring. By minimality, the restrictions are classical.

If 16 divides n, every n/p is at least 16 and divisible by eight, so all these restrictions are inverse rotations. Otherwise n=8u with u odd and composite. Each odd p dividing u gives an inverse restriction in degree 8u/p≥24. The remaining maximal degree is 4u, where the only additional possibilities are Bracken–Leander and its reciprocal. Its overlap with 8u/p has degree 4u/p≥12. The three-bit Bracken–Leander exponent reduces there to weight at most three, while every inverse rotation has weight 4u/p−1. Taking a compositional inverse preserves the inverse orbit and rules out the reciprocal as well.

For two of the maximal degrees a,b, their rotation indices agree modulo gcd(a,b), by restriction and the multiplicative order of 2 modulo 2^gcd(a,b)−1. Generalized CRT gives a common rotation; undo it so the normalized exponent d restricts to the actual inverse at every maximal proper subfield. In particular d+1 is divisible by

    H = lcm_{p|n, p prime} (2^(n/p)−1) = (2^n−1)/Φ_n(2).

Take valuations to prove the identity. Inclusion–exclusion expresses the maximum of the valuations in this lcm as an alternating sum of the minimum valuations of nonempty subcollections. The gcd for a subcollection indexed by S is 2^(n / product(S))−1. The product definition of Φ_n(2) gives the stated quotient.

Put Q=2^(n/2). At a nonzero input the normalized power is χ(x)/x where χ(x)=x^(d+1). Its order k=(2^n−1)/gcd(2^n−1,d+1) divides Φ_n(2). This character is trivial on GF(Q), so k equals the plus-sign index in W23's small-index inverse-twist theorem. Order one gives the ordinary inverse. For k>1, W23 proves a six-input obstruction if Q≥256 k^4. Thus the nonclassical case requires k>2^(n/8−2). [W23's theorem and index conventions](../../../w23/runs/20261204-a401119/inverse-index/INDEX-TWIST-MANUSCRIPT.md) · [Common rotation](SIMULTANEOUS-INVERSE.md)

## Bounding the remaining factor

Let b=n/rad(n), hence b≥4, and z=2^(−b). All nontrivial factors in Φ_n(2)/2^φ(n) are of the form (1−z^j) to exponent +1 or −1. Their positive integer indices j are distinct. The product of any subset in the denominator is at least 1−Σ_{j≥1} z^j = 1−z/(1−z)>1/2. This proves Φ_n(2)<2^(φ(n)+1), contradicting the necessary lower bound when n≥8φ(n)+24.

If the number of distinct primes of n is even, the lowest factor 1−z occurs in the numerator. The remaining denominator factors have product at least 1−z²/(1−z)>1−z. Therefore Φ_n(2)<2^φ(n). Now n≥8φ(n)+16 suffices.

For N=8 times the product of the odd primes through 79, φ(N)=1601762809657577143114137600000 and N−8φ(N)=56476592102074486683237416520. For n divisible by N, φ(n)/n≤φ(N)/N and therefore n−8φ(n)≥N−8φ(N)>24. The odd part at every such multiple is composite. Equivalently, it suffices to prove the universal conjecture on the complement of this explicit progression. The mathematical descent uses W23's ordinary small-index theorem. [Integer checks](check-cyclotomic.py)
