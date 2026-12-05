# Factorial moments with unrestricted support indices

For the A359795 step, write m and n for the ordinary and exceptional support cardinalities. The two odd-support moments cannot agree when both cardinalities are at most 101. This assertion permits arbitrarily large indices and makes no adjacency assumption. The existing singleton, modulo-three and m=n+2 theorems deal with their stated cases. The other 1667 cardinality pairs are covered by the following calculation. The full step permits larger cardinalities.

## A lower bound and an upper bound

Let w₁,…,w_s be positive integer weights, each at least M>1. For positive d define W_d as the sum over subsets of the product of their weights times the rising factorial (d)_k, with k the subset size. Put L=(d)_s∏wᵢ. Then

    L ≤ W_d < L M/(M−1).

For the elementary symmetric functions, M e_k ≤ (k+1)e_(k+1) for k<s. To see this by induction, insert a weight w≥M. In the term M(e_k+w e_(k−1)), the first summand is at most w e_k and the second at most wk e_k. Their sum is at most (k+1) times the new e_(k+1). The zero degree case holds directly. Multiplication by (d)_k gives M(d)_ke_k ≤ (d)_(k+1)e_(k+1), since d≥1. Summing backwards yields the strict upper bound. The included Lean file verifies both bounds for the recursive moment and the exact integer comparison below. The recursion is W_d(w::S)=W_d(S)+d w W_(d+1)(S), the canonical powerset insertion identity.

Write a=m!, b=(n+2)!/2, and let the full products be 2^u and 2^v. Except at m=n+2, the larger factorial divided by the smaller one is an integer N containing an odd factor, for positive odd m,n. If m≤n, this quotient contains the odd factor n+2. If m≥n+4, it contains the odd factor m. Equality of the two moments would put a dyadic power strictly between N(M−1)/M and NM/(M−1). When M>N the only integer in that open interval is N itself; the power has nonnegative exponent since N≥2. Consequently, equality forces M≤N.

A fixed exceptional shape i₁,…,i_n relative to its least index therefore admits only finitely many simultaneous shifts against any ordinary support. If m≤n use M≤(n+2)!/2. If m≥n+1, then (n+1)! M^(n+1) ≤ W_1 < (n+2)! M^n 2^(Σi_j), hence M<(n+2)2^(Σi_j). Here the minimum weight agrees on the two sides by the valuation of the first nonconstant term. The fixed-shape argument also works when the ordinary cardinality is even and at most n if the exceptional cardinality is odd.

## Deciding the cardinality pairs

For a fixed cardinality, the normalized moment increases strictly with each reciprocal weight. Its maximum with prescribed minimum M is attained at M,2M,4M,…, and its infimum is at least 1+1/((d+s−1)M). These rational bounds restrict 2^(u−v) and M. For the 101 bound, 1549 of the 1667 remaining pairs are decided at this stage. The other 118 pairs leave 173 triples of cardinalities, least weight and exponent difference to investigate.

At a partial assignment let A and B be its two moments, with all currently assigned exponents at most h. If A≠B then the least exponent e of any next weight must be at most v₂(A−B). When e<v₂(A−B), both sides must include e. At equality precisely one side must include e. This follows because adding 2^e changes a moment by d 2^e times an odd integer; both d and all row moments at even weights are odd. The algorithm branches at every allowed exponent. When one support is full, the next exponent on the opposite side is forced exactly by the positive residual until it vanishes or the next step fails.

To bound a partial normalized moment below, send all unassigned weights to infinity. The remaining terms give the same normalized moment on the assigned weights with rising-factorial start parameter increased by the number of unassigned weights. To bound it above, assign the remaining weights consecutive exponents above h. If a nonterminal prefix had equal moments and compatible bounds, the finite search would record that prefix separately. There are zero such prefixes and zero full equalities across all 6143 nodes for cardinalities up to 101. For comparison, cardinalities up to 35 take 1804 nodes after the leading calculation leaves 45 cases.

Run the integer and rational programs at 35 or 101 in this directory. The powerset recursion and leading-ratio theorem compile with Lean 4.33.1.

    python leading_pairs.py 101
    python cardinal_prefix.py 101
    lean LeadingMoment.lean
