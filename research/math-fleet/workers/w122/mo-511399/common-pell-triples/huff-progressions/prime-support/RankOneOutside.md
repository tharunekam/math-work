# Reciprocal ratios outside a fixed cofactor

Suppose two distinct proper matched rows in an integral, globally primitive reciprocal presentation have their four reduced numerical factor ratios R₁,S₁,R₂,S₂. At any fixed set of primes, discard their valuations. If the remaining valuation vectors on all rows span a group of rank at most one, the remaining part of the gcd G is bounded explicitly in terms of H, its part at the discarded primes. Specifically,

    G/H ≤ (2H)^24.

When all the nonzero powers of the outside generator have only numerator primes, meaning that one of the generator or its inverse is an integer, the stronger bound is (2H)^12. The number of outside primes and all valuations are unrestricted.

## Gap estimate for a rational base

For outside rank one choose a primitive integral direction of valuations (coordinates with gcd one). It gives a positive rational generator A/B in lowest terms, choosing A>B. Each outside ratio is (A/B)^m for a signed integer m. At a prime of the generator having odd valuation, the row product parities show that all four-term cross-products uᵢvⱼ in the eight-term equation have the same valuation parity after the square roots are removed. Consequently the monomial exponent differences in A/B are integers. The contribution of primes dividing the fixed H can be cleared exactly as in PrimaryDivisorBalance.md: the resulting positive integer coefficients divide H². The signs are four positive and four negative.

In a minimal vanishing block, shift its exponents to make the smallest zero. Multiply by a power of B to obtain an integer equation. At a cut between consecutive exponents e<f the nonzero numerator of the lower partial sum, cleared with B^e, is divisible by A^f because gcd(A,B)=1. It is at most 4H² A^e in absolute value, since A>B. Thus A^(f−e)≤4H². Four spanning adjacent differences and the verified inverse matrix bound 3 give A^M≤(4H²)^6, where M is the largest absolute ratio exponent in this pair. Every other proper row can be paired with a different one, and the same applies to a self-paired source.

If the outside rank is nonzero, one can choose a pair with a nonzero exponent. Full difference rank forces a minimal block with at least two different exponents. Its integer polynomial in A/B has nonzero leading and constant coefficients of magnitude at most 4H² by minimality. Thus A and B each divide a nonzero signed sum of at most eight divisors of H². In particular A,B≤4H². In the prime-power special case this gives q≤4H² for every prime divisor of the normalized G.

At every outside prime a primitive specialization has a unit row entry. If the prime is absent from the generator it is absent from G. Otherwise its gcd valuation is at most the absolute generator valuation times M. Hence G/H divides (AB)^M and is at most (2H)^24. If B=1 the exponent improves by a factor of two. Rank zero similarly forces G/H=1. The proof gives a finite census: enumerate coprime primitive directions 1≤B<A≤4H², then all |m|≤floor(log_A((2H)^12)) and all allowed placements dividing H. 'Primitive direction' requires that the gcd of the nonzero prime valuations of A/B is one. Every candidate row and chart can be checked by rational equality and exact original square products.

## Absolute cyclic obstruction

Even two unequal positive matched rows cannot have all four ratios in a single cyclic subgroup of positive rationals. This part has a short proof independent of the general gap estimate. Invert the individual ratios so Rᵢ≥1,Sᵢ>1; these inversions preserve the squared slope. A fixed first ratio gives at most one second ratio since (S−1)²/S is strictly increasing for S>1. Otherwise write R₁=(A/B)^m, R₂=(A/B)^k with m<k, and S₁=(A/B)^n,S₂=(A/B)^l with n,l>0. All exponents are nonnegative. With u=√R and v=√S, the shared slope (v−1/v)/(u+1/u) is positive. We have v₂>v₁ and

    v₂/v₁ < (v₂−1/v₂)/(v₁−1/v₁) = (u₂+1/u₂)/(u₁+1/u₁) < u₂/u₁.

Therefore k+n>m+l. Directly clearing the rational squared slopes gives

    (AB)^(m+l)(A^n−B^n)²(A^k+B^k)²
        = (AB)^(k+n)(A^l−B^l)²(A^m+B^m)².

Cancel (AB)^(m+l) and reduce modulo any prime dividing A. On the left the residue is B^(2n+2k), which is nonzero; the right side is zero. Here m may vanish, so a self-paired source is also covered. Because any finitely generated subgroup of the positive rationals of rank one is cyclic, every actual pair of different reciprocal orbits certifies multiplicative rank at least two.

The native Lean companion treats equality at a fixed first ratio, both ratio inversions, an exponent-zero source, the cleared equality over the integers, and the original rational slope itself. Its distinct native verification branch is verify/w122-reciprocal-cyclic-20261207. Its compilation status is established by the actual run on the file's commit.
