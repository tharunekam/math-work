# A probability distribution determined by the exact signed recurrence defects

For n≥9 the genuine signed sequence g_d=layerSize(n,d) begins 1,4,11,20,32. This follows from injectivity of the integral radius-four ball: 8<n and α⁴+α⁻⁴=√13<n. Set q=1/φ and Q(X)=1+3X+6X²+5X³+X⁴. For every k≥5 set b_k=g_(k−1)+g_(k−2)−g_k, taking g_d=0 beyond the diameter. The sharp signed Fibonacci recurrence proved at c6c18b6bbd86f4715256e2c8d8b6f50f6e4555a4 makes every b_k nonnegative.

There is an exact probability distribution on integer radii,

    Pr(K_n=k) = b_k q^k / Q(q),         k≥5.
    Pr(K_n>d) = q^d(g_d + q g_(d−1)) / Q(q),      d≥4.

Indeed Q(X)−(1−X−X²)Σ g_d X^d = Σ_(k≥5)b_k X^k. Since q+q²=1, evaluation at q normalizes the total. Alternatively the drop in q^d(g_d+qg_(d−1)) between d and d+1 is exactly b_(d+1)q^(d+1); the terminal value is zero and the starting value at d=4 is Q(q). No randomness of words, expansion theorem or independence assumption enters these identities. K_n is defined by this distribution.

The sharp protected-prefix theorem implies Pr(K_n>⌊5.3374 log n⌋)=1−o(1) as n grows. More precisely its power-saving relative collision estimate at the chosen strict exponent gives an error O(n^(−η)) for some η>0 at this radius and its predecessor. At every larger or smaller radius there is also the unconditional upper tail

    Pr(K_n>d) ≤ C min(1,n³ φ^(−d)).

Use g_d≤|SL₂(ℤ/n)|≤n³ in the exact formula; the cardinality bound is the standard product n³∏_(p|n)(1−p⁻²), also obtained by fixing a primitive column and its n determinant-one completions. Therefore Pr(K_n>(3/log φ)log n+s)≤C φ^(−s) for all s≥0, absorbing integer rounding. In particular

    5.3374 log n−O(1) ≤ E K_n ≤ (3/log φ)log n+O(1).

The lower bound follows from the stated polynomial error and the upper bound by summing the geometric tail. Differentiating the finite polynomial identity also gives the exact mean q[Q′(q)+(1+2q)P_n(q)]/Q(q), where P_n(X)=Σg_dX^d.

The distribution is related to the original open problem without approximating adjacent differences. For d≥4 with g_d+qg_(d−1)>0, its conditional probability of ending at d+1 is

    Pr(K_n=d+1 | K_n>d) = q b_(d+1)/(g_d+qg_(d−1)).

The original next sphere increases weakly exactly when this quantity is at most q g_(d−1)/(g_d+qg_(d−1)). This locates most normalized recurrence loss between the protected prefix and the volume scale. Establishing one crossing of the displayed threshold at every modulus is still required for universal unimodality.
