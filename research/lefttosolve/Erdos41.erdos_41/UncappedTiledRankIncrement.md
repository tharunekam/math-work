# Uncapped cubic span bounds on every moving rank interval

Let a₁<a₂<⋯ be any ordinary integer B₃ row, with no upper growth assumption. The row may vary between finite sampled intervals provided it is defined through the largest tested rank. Fix 0<t₀<1 and c>0. For r sampled by dr/r on intervals of diverging logarithmic width, define

    p = limsup P[a_floor(r)−a_floor(t₀r) ≤ c r³].

Write W(t)=sqrt((1+t)/(t(1−t³))) and L(t)=floor(log t₀/log t). Then

    p ∫_(t₀)^1 W(t) sqrt(1−t^(3L(t))) dt ≤ sqrt(6c).       (1)

The bound is uniform in the starting ranks, the row, and its diameter. The [integer audit](verify_uncapped_tiled_cost.js) and [receipt](receipts/uncapped-tiled-increment.json) give the following strict upper frequencies.

| Starting rank ratio | Displacement threshold divided by r³ | Upper frequency |
| --- | --- | --- |
| 1/2 | 1/10 | 0.635 |
| 3/4 | 1/50 | 0.551 |
| 9/10 | 1/500 | 0.427 |
| 19/20 | 1/4000 | 0.300 |
| 99/100 | 1/500000 | 0.134 |

The last three rows test whether the displacement is bounded above by twice the cube of the tested rank width. Thus even without a growth cap, at more than 86.6 percent of moving logarithmic ranks the last one percent has span exceeding that local cubic deadline.

**Finite energy with unrestricted physical diameter.** Use the symmetric weights and difference cloud V of [WeightedRankIncrementCost.md](WeightedRankIncrementCost.md) on m≤i≤n=Bm with h=m³. The primitive four-site contribution to ∫V² is ≤2 log B+2/m by the fixed-coordinate multiplicity of at most two and the normalized triangular kernel. For the canceled configurations choose a matching positive/negative pair of coordinates (four choices) and their three free rank indices. There are at most 4n³ such labeled quadruples. Each weight product is at most 1/m and the triangular kernel is at most 1/h. Therefore

    ∫V² ≤ 2 log B+2/m+4B³/m.

Fix K>0. Test against the even inverse-square-root function of the companion proof, cut off at |s|≤2Kn³+h. Restrict the resulting lower Cauchy test to pairs with a_i−a_j≤2Kn³. The square of the restricted sum in equation (2) of that proof is at most

    [2 log B+2/m+4B³/m] [1+log(2KB³+1)].

This bound needs neither an initial segment anchor nor a bound on a_n.

**Limit.** In the finite rectangle argument of the companion proof first multiply min(H,G(r,t)^(−1/2)) by a continuous piecewise-linear cutoff equal to one on G≤K and zero on G≥2K. Every nonzero rectangle term then lies below the physical cutoff above. The clipped function has bounded derivative where it is nonconstant and has compact support in the G variable, so the error in replacing a real r by an adjacent integer is uniform even when a_i−a_j is large. Indeed G changes only by a multiplicative factor 1+O(1/r) while the old entries remain fixed on the rectangle. Replacing G by G+h/r³ inside the inverse-square-root factor costs at most H³/(2C³) once r≥Cm. Send the lower block scale m to infinity at fixed B,C,K,H and trimmed t. Send B to infinity and then C to infinity as in the companion proof. Increasing H and K and removing the t trim gives for every weak moving limit, allowing G=+∞ with inverse square root zero,

    ∫₀¹ sqrt((1+t)/t) E[G(r,t)^(−1/2) |t] dt ≤ sqrt(6).

Use [0,+∞] as the compactified state variable, and choose the cutoffs increasing with K. Weak convergence before removing the cutoffs uses bounded continuous quantities.

**Tiling.** Sample an auxiliary j among the L(t) rank intervals inside [t₀r,r] with weights proportional to t^(3j), as in [TiledRankIncrementCost.md](TiledRankIncrementCost.md). The unconditional limiting distribution at r'=t^j r agrees with that at r, since the shift in log rank is uniformly bounded. Within the selected outer short-span event the conditional mean of G(r',t) over j is at most c(1−t³)/(1−t^(3L)). All such selected increments on the event are bounded by c/t₀³. This last bound permits Jensen inside the event even when other increments have infinite limiting values. Keeping only the nonnegative cost on a limiting bad event of mass p gives (1).

**A closed-form estimate.** Put ε=1−t₀. Since 1−t^(3L) is at least both 1−t³ and 1−(t₀/t)³, it is at least 1−t₀^(3/2). Also W(t)≥sqrt(2/[3(1−t)]). Therefore

    p ≤ 3 sqrt(c)/(2 sqrt(ε(1−t₀^(3/2)))).

For a displacement threshold C times the cube of the last ε fraction of ranks, c=Cε³ and the upper frequency is at most (3/2)sqrt(C ε). This statement is uniform for each fixed ε in (0,1), and hence its right side tends to zero as ε decreases. The table uses the larger, directly estimated integral in (1). All computations concern (1) as a written analytic implication; its convergence argument has not been formalized in Lean.
