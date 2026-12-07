# The lower limiting ratio is an integer for every admissible base

Fix an integer c congruent to 3 or −3 modulo 8. Let D(n) be the least modulus in the registered triangular-power problem. **Without any conjecture about the distribution of primes, the lower limit of D(n)/n is an integer between 1 and 8.** It is unchanged when c is negated or raised to a positive odd power.

Here is an exact criterion for which integer occurs. Start a list with 8. Include 4 if infinitely many safe primes exist. For b in {1,3,5,7} and s ≥ 0 with j = b·2ˢ < 8, include j if infinitely many primes p = 1 + b·2ᵃ, p ∤ c, satisfy

    v₂(ord_p(c)) = a − s.

Then the lower limit is the smallest integer on the list. The exponents a tend to infinity in each such infinite family. The criterion uses infinitude only, without a condition on gaps between consecutive primes. For example, 6 can enter from primes p = 3·2ᵃ + 1 for which the two-part of the order is exactly 2ᵃ⁻¹. A gap estimate is a separate issue for convergence of the full sequence.

## Prefix capacities

Write L(t) for the largest prefix on which the triangular exponents Tₖ = k(k−1)/2 are distinct modulo t, starting at k = 1. Use the exact formula

    L(t) = min { (o + 2t/o − 1)/2 : o odd, o divides t }.

In particular L(t) ≤ t, and L(t) ≤ L(t′) when t divides t′. For t = x d with x a power of two and d odd we have L(t) ≤ x + (d−1)/2. For fixed d and x growing this is an equality: any proper odd divisor o of d gives the term x(d/o) + (o−1)/2, eventually larger. The published proof on this branch also shows that every sufficiently large least modulus for a fixed admissible c is a unit problem after removing its common factor with 2. All uses of that exclusion here are asymptotic. [Triangular collision formula and nonunit elimination](../safe-and-fermat-prime-equivalence.md)

Pigeonhole gives D(n) ≥ n. The choice n = 2ᵃ and m = 8n gives D(n) ≤ 8n: the order of c modulo 4n is n for large a, and L(n) = n. Thus the lower limit lies in [1,8]. For every prime p ∤ 2c the actual separated prefix at p has length L(ord_p(c)). Taking n equal to that length supplies an upper bound using the least modulus, even when some smaller modulus also works.

## Prime moduli below ratio eight

For primes p tending to infinity write p−1 = x b, where x = 2ᵃ and b is odd. If x ≥ 4 and b ≥ 9, the capacity divided by p−1 is at most 1/b + 1/(2x). Its limsup is at most 1/8. Indeed, for bounded b one passes to a fixed b and x tends to infinity; for bounded x one passes to a fixed x and b tends to infinity; if both diverge the bound tends to zero. This rules out a subsequence with p/n ≤ 8−ε separated terms at n for any fixed ε > 0.

If x = 2 and b = A B is composite, choose 3 ≤ A ≤ B. The odd divisor B of p−1 gives L(p−1) ≤ (B+4A−1)/2. Dividing by 2AB and using B tending to infinity gives limsup at most 1/12. When x = 2 and b is prime, p is safe. For large p, c is neither zero nor ±1 modulo p. Its order is b or 2b, whose capacities are (b+1)/2 and (b+3)/2 for b ≥ 5. Thus the ratio of p to its own capacity tends to 4 along any infinite safe-prime family.

It remains to consider bounded b in {1,3,5,7} with x tending to infinity. The order is (x/2ˢ)d for an odd divisor d of b. The capacity bound gives L ≤ x/2ˢ + (b−1)/2. A bounded ratio p/L forces s to stay bounded. On passing to fixed s and d the exact formula gives p/L tending to b·2ˢ. This proves the stated prime criteria in both directions for values below 8.

## Composite least moduli below ratio eight

Consider m = D(n) tending to infinity along a subsequence with m/n ≤ 8−ε. The earlier nonunit exclusion applies. Even m with 2-adic valuation 1 or 2 has its prefix separated already by its odd part. Every remaining even m has capacity at most m/8. For odd prime powers pᵉ, e ≥ 2, the existing bound L(φ(pᵉ)) ≤ 3m^(2/3)/2 is o(m). [Composite-modulus bounds](../safe-and-fermat-prime-equivalence.md)

For the remaining odd m write λ for its Carmichael exponent. The order of c divides λ. A pure two-power λ would force m to be a squarefree product of odd primes, and the largest local order would already realize the order modulo m at a single proper prime factor. This contradicts minimality. Otherwise L(λ) ≤ λ/3+1. For r distinct odd primes dividing m, φ(m)/λ ≥ 2^(r−1), since each prime-power totient is even and λ is their least common multiple. If r ≥ 3 this gives n ≤ m/12+1.

Consequently m has exactly two distinct odd prime-power components. Put λ = x b, x ≥ 2 a power of two and b > 1 odd. For b ≥ 5, the same elementary capacity bound gives limsup L(λ)/λ ≤ max(1/5,1/4) = 1/4, by separating bounded and unbounded x,b as above. Here λ tends to infinity since n does. Since λ ≤ m/2, this rules out the strict gap below eight. Hence on an infinite subsequence b = 3, x tends to infinity, and n ≤ λ/3+1. The integer φ(m)/λ must then equal 2: a value at least 3 gives n ≤ m/9+1.

The two component totients therefore have gcd 2. Their common odd part is trivial and the smaller of their two-adic valuations is 1. The component attaining that valuation has totient 2 or 6, so it is one of 3, 7, 9. Denote the other prime power by P. If the small component is 3 then λ = φ(P) ≤ P and n ≤ P/3+1, giving liminf m/n ≥ 9 on that subsequence. If it is 7 or 9 then λ = 3φ(P) and φ(P) is a pure two-power. Thus P is a Fermat prime with P−1 = x, and n ≤ P. The component 9 cannot occur with the strict gap below eight. For the component 7, if ord_P(c) has two-part smaller than P−1, the order modulo 7P divides 3(P−1)/2 for all sufficiently large P, giving n ≤ (P−1)/2+1 and liminf m/n ≥ 14. Any surviving infinite composite subsequence therefore supplies infinitely many Fermat primes at which c has full order. This adds 1 to the prime list. At these primes n = P−1 is separated, so the overall lower limit is 1.

## Taking the lower limit and changing the base

Every listed integer below 8 gives the corresponding upper bound by taking the full separated prefix at each of its primes. The dyadic sequence gives the bound 8. Conversely, along a sequence approaching any lower limit below 8, the composite classification forces a listed 1 or the prime classification furnishes a listed integer at most that lower limit, since n is at most the actual capacity of its modulus. This proves equality with the minimum.

An odd positive power of c preserves the two-part of its multiplicative order at every odd prime not dividing c. Negation preserves that two-part whenever it is at least 4: multiplication by the element −1 of order two leaves unchanged the order of a cyclic two-primary component of order at least four. A component of order at most two stays of order at most two, so it cannot produce a bounded index s at unbounded a. The safe-prime alternative is independent of c. This proves invariance of the lower limit under both operations.

The finite audit checks the exact capacity formula against first repeated triangular residues up to order 4096 and tests the two-prime-power classification and the order transformations. The proof above establishes the unbounded statement. Sun's conjectured ordinary limit additionally requires the relevant prime-distribution assertions. [Finite audit](check.py) · [Receipt](replay.json)
