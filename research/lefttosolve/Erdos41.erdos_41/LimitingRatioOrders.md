# Which limiting ratios force every sequence to be eventually Bₕ?

Fix h≥1. For λ>1 call λ exceptional if some nonzero integer polynomial F has F(λ)=0 and both the sum of its positive coefficients and the absolute sum of its negative coefficients are at most h. Zero coefficient powers may be removed from both ends. Write E_h for this set.

The following are equivalent for λ>1.

1. λ is outside E_h.
2. Every positive sequence with consecutive ratios tending to λ is Bₕ on some tail.
3. There are η,c>0 such that for every finite positive sequence with every successive ratio in (λ−η,λ+η), every nonempty signed sum on disjoint positive and negative index supports using at most h terms per sign has absolute value at least c times the greatest term it uses.
4. For every sequence of positive envelopes E(n) tending to infinity, every sequence of positive integers obeying |a_n−floor(λ^n)|≤E(n) **and** a_n/λ^n→1 is eventually Bₕ.

In fact whenever λ is exceptional, for *each* such envelope there is a counterexample in (4). The extra relative-error condition matters when an envelope itself grows exponentially.

## Compactness of discrete gaps

If (3) failed outside E_h, take finite lists with all ratios within 1/t of λ and nonempty disjointly supported signed combinations of absolute value less than 1/t times their largest used term. For t large these ratios exceed some fixed ρ>1. Normalize by the largest used term a_N. Pass to a subsequence of fixed length and signs with the exponents in decreasing order. Each integer gap from N becomes constant or tends to infinity. A term at constant gap d tends after normalization to λ^(−d); one at a divergent gap vanishes by the bound ρ^(−d). At gap zero all signs agree by disjointness and at least one occurs. The resulting zero Laurent polynomial is therefore nonzero formally. Clearing negative powers produces a polynomial exhibiting λ∈E_h, a contradiction.

This gives (1)⇒(3). Applying (3) beyond the start where all ratios lie in the prescribed interval gives (2). Sequences with a_n/λ^n→1 have their consecutive ratios tending to λ, giving (2)⇒(4).

## Slowly growing perturbations can realize every exceptional relation

Take λ∈E_h and clear any common coefficient divisor so that F(X)=∑c_i X^i has coefficient gcd one. Let U and V be its positive and negative coefficient masses, both nonzero, max(U,V)≤h. Use integers d_i with ∑c_i d_i=1, setting d_i=0 at unused indices. Write b_n=floor(λ^n). Choose successive disjoint sections of indices consisting of a low position m and a block N,…,N+deg F, with m→∞ and N chosen after m. All positions in a new section exceed those in the preceding section.

Balance the coefficient sum by inserting coefficient V−U at m if U≠V. Thus the provisional signed value is

    D = ∑_i c_i b_(N+i) + (V−U)b_m.

The exponential contributions from the high block cancel exactly since λ^N F(λ)=0. Hence |D|≤U+V+|U−V|b_m independent of N. Leave a_m=b_m, change the high terms to a_(N+i)=b_(N+i)−d_i D, and retain b elsewhere. The corrected signed sum is zero, both sides have exactly max(U,V) terms, and their index supports are disjoint. Choose N so all high-index envelopes exceed the correction bound and each relative error there is at most 1/m. This is possible for every E(n)→∞. The altered sequence is eventually positive and strictly increasing because a_n/λ^n→1. The disjoint sections supply genuine equal multisets sums of unequal index multisets arbitrarily far out; padding to h gives the desired counterexample. Finitely many initial values may be chosen positive without affecting any assertion on a tail. This proves (4)⇒(1).

## The exceptional spectrum is scattered

E_h is countable since it consists of roots of integer polynomials. It is also closed relative to (1,∞), and successive accumulation-point sets disappear after at most 2h−1 steps. More precisely let E_(h,s) denote the subset admitting a polynomial with at most s nonzero coefficients. Every accumulation point of E_(h,s) inside (1,∞) belongs to E_(h,s−1).

To prove this, take distinct exceptional bases converging to λ>1. Normalize each polynomial by dividing by its largest power of X, leaving a nonzero coefficient at gap zero and at most s−1 further monomials. The coefficient values are bounded integers, so the support size and the coefficients can be made constant on a subsequence. Each ordered gap can be made constant or divergent. If they all became constant then every base in the subsequence would be a root of the same nonzero Laurent polynomial, which has only finitely many roots. Thus a term vanishes to infinity; its contribution at these bases tends to zero uniformly since they are eventually bounded below by ρ>1. The remaining finite Laurent polynomial has a nonzero constant coefficient and vanishes at λ. It uses at most s−1 terms with the same sign budgets. Since E_(h,1) is empty and s≤2h, the stated derivative bound follows.

Finally E_h∩ℚ consists precisely of p/q>1 in lowest terms with p≤h. The linear polynomial qX−p supplies the exception when p≤h. Otherwise the nonzero constant coefficient of a polynomial vanishing at p/q, after removing any initial power of X, is divisible by p, contradicting the budget h. Thus every transcendental base and all rationals outside this finite list belong to open intervals of uniform separation in (3). The stronger bounded-error classification within the exceptional rational case appears in `RationalPowerOrder.md`.
