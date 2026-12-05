# Optimal recovery inequality on each finite window of true signed radii

For the original signed sphere counts g_d, any integer L≥2 and any radius d≥L+3 satisfy

    (F_(L+1)−1)g_d ≤ F_L · (g_(d−1)+···+g_(d−L)),

where F₀=0 and F₁=1. Thus in the window of L+1 ranks ending at d the final rank has proportion at most F_L/(F_(L+2)−1). The bound holds even on a decreasing side or inside a hypothetical valley. It depends on the observed L preceding ranks, with no additive correction. For example at L=10 the final radius contributes at most 5/13 of the eleven-rank mass. The constant tends to φ⁻² exponentially in L. This strengthens the elementary three-rank inequality and gives sharp quantitative constraints on a recovery after a drop.

Put A=F_L, B=F_(L+1)−1 and t_j=B F_(j+1)−A(F_(j+2)−1) for 0≤j≤L−1. Then t₀=B, t_(L−1)=0, t₁=B−A, and t_j=t_(j−1)+t_(j−2)−A. These weights are nonnegative: the ratios F_s/(F_(s+1)−1) decrease for s≥2, as follows by expanding consecutive products using Cassini's identity; their cross-product difference is F_(s−1)+(−1)^(s+1). The exceptional s=1 has zero denominator and positive t₀. Also t_(L−2)≤A by F_(L−1)(F_(L+1)−1)≤F_L² from Cassini. For L=2 this last inequality is equality.

Take x_i=g_(d−i). By the signed Fibonacci upper recurrence the deficits x_(j+1)+x_(j+2)−x_j are nonnegative for 0≤j≤L−2: its lowest application is at signed radius d−L+1≥4. Multiplying each deficit by t_j and adding (A−t_(L−2))x_L telescopes exactly to AΣ_(i=1)^L x_i−B x₀. This proves the bound, including L=2. It uses only integer arithmetic. To see optimality under these local assumptions, start the forward window with 0,1 and enforce Fibonacci equality at every step. The endpoint is F_L and the preceding L values sum to F_(L+1)−1. No smaller quotient can follow merely from the same local information.

The companion generator instantiates the explicit integer dual certificates at every width 2 through 24 and at 32,48,64 in stock Lean. It generates a theorem over arbitrary integer inputs satisfying the displayed recurrence inequalities and positivity of the last boundary value. The all-width mathematical identity above is independent of these finite instances.
