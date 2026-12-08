# The largest feasible primitive offset has sharp asymptotic slack 59/100

**Formal endpoint.** The full two-sided result now has a [pinned Lean theorem](../../../lemmas/SunGapEndpoint.lean) and [kernel receipt](../../../verification/pointwise-representability/sharp-endpoint.json). Every n≥2 satisfies the stronger strict bound 100F(n)>41n. For every precision and cutoff there is a larger represented n≡7 modulo 8 with relative slack arbitrarily close to 59/100.

For an integer n ≥ 2 let F(n) be the largest offset at most n among
9ᵇ+25ᵈ, 4·9ᵇ+25ᵈ, and 9ᵇ+4·25ᵈ, with b,d ≥ 0. The offset 2 exists, and the size bound leaves only finitely many exponents. On n ≡ 7 modulo 8, these are exactly the shapes allowed by the primitive residue test. F measures the location of the offset before testing its remainder for two squares.

**Theorem.** For every n ≥ 2, 100F(n) > 41(n−1). As n tends to infinity through 7 modulo 8, the limit superior of (n−F(n))/n is exactly 59/100.
The same limsup holds if n ranges only over inputs that already have an explicit Sun representation. In particular, for every ε > 0 there are arbitrarily large represented inputs for which every representation has free square sum greater than (59/100−ε)n.

## The universal bound

Put T=n−1. Let X be the largest element at most T of the interleaved sequences 9ᵇ,4·9ᵇ. Let Y be the corresponding largest element for 25ᵈ,4·25ᵈ. Each sequence starts at 1. If X or Y is at least 41T/100, pair that term with the other side's unit term. The offset is at most n and is strictly greater than 41T/100. This uses at most one even restricted root.

Suppose both are smaller. If X=4·9ᵇ, its successor 9ᵇ⁺¹ is larger than T, giving X>4T/9>41T/100. Thus X=9ᵇ with 4X>T. The consecutive ratios of the second sequence alternate between 4 and 25/4, so Y>4T/25. Consequently X+Y>T/4+4T/25=41T/100. This is an admissible shape since X is the square of an odd root, and X+Y<82T/100≤n.

## A sequence attaining the constant

There are pairs of integers b,k tending to infinity for which 2·3ᵇ/5ᵏ tends to 1. Indeed log(3)/log(5) is irrational by uniqueness of prime factorization. Its multiples are dense modulo one. Translating by log(2)/log(5) and taking an increasing sequence of b approaching an integer modulo one gives the claim, with k the nearest integer. The elementary density statement follows by pigeonholing the first N+1 multiples into N equal intervals. This produces a nonzero modular step of distance less than or equal to 1/N from an integer. Positive multiples of this step, in either orientation, form a 1/N-net up to their first wrap. Every tail is a translate of the same dense orbit.

Write A=2·3ᵇ and B=5ᵏ with k≥1. Let m=min(A,B), take x to be the largest odd integer strictly below m, and put n=x²+6. For large m, n<m² because x≤m−1. We have n≡7 modulo 8 and n=1²+1²+2²+x², an explicit representation. Also n/A² and n/B² both tend to 1 because m−2≤x<m and A/B tends to 1.

Every first term in a feasible primitive offset is at most 9ᵇ=A²/4. The next term in that side's ordered sequence is A²>n. Every second term is at most 4·25ᵏ⁻¹=4B²/25 because the next term is B²>n. Their sum has one even restricted root and is itself feasible for all sufficiently large pairs, since its ratio to n tends to 1/4+4/25=41/100. Hence F(n) is exactly that sum along this tail of the sequence. The universal bound gives the reverse limsup inequality.

**A finite check.** With b=14 and k=10 take n=91,507,150,687,975. The maximum feasible offset is 9¹⁴+4·25⁹. Every representation leaves more than 58.32% of n in the two free squares, although n itself has the explicit representation above. The independent integer script enumerates all three shapes at this input and at additional larger inputs. [Verification script](check.py) · [Exact outputs](receipt.json)

The upper bound guarantees a feasible offset. Its remainder need not be a binary norm. The lower examples apply to all representations because every actual representation is subject to the same size bound.
