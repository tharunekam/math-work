# A necessary 2-adic condition on the prime factors

Let n be an odd composite with at least two distinct prime factors. Write the factorization as n = ∏ pᵢᵉⁱ, and let sᵢ = v₂(pᵢ−1). Let c be the least positive return in the registered binary orbit and d the order of 2 modulo n. As established in `lean/GroupOrbit.lean` and `lean/GroupBounds.lean`, c counts odd representatives in the doubling subgroup and c < d, since both 1 and 2 occur.

If n−1 = 2ˣc, then

    x ≥ 1 + ∑ sᵢ − max sᵢ.

In particular, writing s = min sᵢ, the sum of the multiplicities eᵢ over the primes with sᵢ = s must be even.

## Proof for arbitrary multiplicities

The unit groups modulo the coprime prime powers give an exponent dividing L = lcmᵢ(pᵢ^(eᵢ−1)(pᵢ−1)). Hence d ≤ L. The product of the quantities in this lcm is φ(n), while the 2-adic valuation of their lcm is max sᵢ. Put S = ∑ sᵢ − max sᵢ. Thus 2^S divides φ(n)/L, giving

    2^S d ≤ 2^S L ≤ φ(n) < n−1.

If x ≤ S, then n−1 = 2ˣc < 2^S d < n−1, a contradiction. Thus x > S and v₂(n−1) ≥ x > S. The assumption of at least two distinct prime factors gives S ≥ s.

For each prime attaining the minimum, pᵢ is 1 + 2ˢ modulo 2^(s+1); every other prime is 1 modulo that modulus. Their product with multiplicities is therefore 1 + 2ˢ ∑ eᵢ modulo 2^(s+1), with the sum restricted to the primes attaining the minimum. An odd sum would give v₂(n−1) = s, contradicting v₂(n−1) > S ≥ s.

For squarefree n, an even number of prime factors must attain the minimum. In particular any three-prime product satisfying the binary equation has exactly two prime factors at the minimum and its third prime has strictly larger 2-adic valuation of p−1. For any given factorization the stronger numerical inequality x > S remains available.

## Direct proof for two distinct primes

Suppose n = pq with p < q odd primes. Set g = gcd(p−1,q−1), u = (p−1)/g, and v = (q−1)/g. The integers u,v are coprime and g is even. If v₂(p−1) and v₂(q−1) differ, exactly one of u,v is even. The integer K = guv + u + v is consequently odd. From pq−1 = gK one obtains

    oddpart(pq−1) = oddpart(g) K ≥ K > guv = lcm(p−1,q−1) ≥ d > c.

The binary equation would imply oddpart(pq−1) ≤ c. Thus it requires v₂(p−1) = v₂(q−1) for every distinct odd prime pair, independently of the sizes of p or q and independently of the decimal period.

## Restrictions in the equal-valuation case

Write s = v₂(p−1) = v₂(q−1). For s = 2, both primes are 5 modulo 8. The quadratic supplementary law implies that 2 is a quadratic nonresidue at each, so both local doubling orders have 2-adic valuation two. Negation belongs to the joint doubling subgroup. In detail, if d is the lcm of the two local orders, d divided by either local order is odd. Therefore 2^(d/2) is −1 modulo both primes. The odd and even representatives pair under negation and c = d/2. The proposed first branch then forces d to divide n−1. This class can be tested entirely inside the base-2 pseudoprimes.

For s = 1, both primes are 3 modulo 4. If one is 3 modulo 8 and the other is 7 modulo 8, then n is 5 modulo 8, forcing x ≤ 2. The existing ratio-two and ratio-four obstructions apply. If both are 3 modulo 8, 2 is a quadratic nonresidue modulo each prime, so their local orders have 2-adic valuation one and the same negation argument applies. If both are 7 modulo 8, each local doubling order is odd. For a base-2 pseudoprime this forces d to divide oddpart(n−1), contradicting c < d and oddpart(n−1) ≤ c. Outside the base-2 pseudoprimes, the pair 7,7 modulo 8 remains to be considered.

Thus outside the base-2 pseudoprimes, the residual first-branch semiprimes have either both primes 7 modulo 8, or both primes 1 modulo 8 with v₂(p−1) = v₂(q−1) ≥ 3 and with no simultaneous negation in the doubling subgroup. These are mathematical restrictions on the first branch. The alternative n+1 = 2ˣ is a separate question.
