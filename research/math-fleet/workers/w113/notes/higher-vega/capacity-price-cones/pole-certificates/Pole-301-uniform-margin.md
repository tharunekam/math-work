# A uniform strict margin on the full Vega16 pole region 301

On every weighting in the closed original price region 301, a half of unordered edge mass at most **3999/200000** times the square of total mass exists. The improvement on 1/50 is exactly 1/200000. The source uses the physical Wagner-core and directed-group constructions of `Pole-301.md`, and one further construction from the opposite independent exterior set.

Normalize total mass to one. Let A be the mass of the maximal independent set I = {9,11,13,14}, R = 1/2 − A, and I′ = {8,10,12,15}. The independent-set guard gives R ≥ 1/10. Let the independent Wagner groups G₀={0,1,2}, G₁={3,4,5}, G₂={6,7} have masses tᵢ and total p. Their prices rᵢ against I are w₁₁,w₉,w₁₃, respectively. Their prices r′ᵢ against I′ are w₈,w₁₂,w₁₀. The original guards give 0 ≤ tᵢ ≤ R, p ≥ 2R, ∑rᵢ ≤ A and rᵢ ≤ 2/5−2R. In particular any two groups together have capacity at least R. The mass of I′ is 1−A−p, so its deficit from half mass is R′=p−R≥R.

Write ε=1/200000, R₀=12507/100000. At R≥R₀ the original Wagner half has margin at least (12R−1)(8R−1)/50. This is increasing in this range and exceeds ε at R₀. Suppose henceforth that R≤R₀ and that the minimum half energy exceeds 1/50−ε.

Use bᵢ=1−tᵢ/R, zᵢ=1/(50R²)−rᵢ/R, s=1−1/(10R), and v=2s². Then bᵢ∈[0,1], ∑bᵢ≤1, zᵢ≥v, and ∑zᵢ≥2−7s+6s². The half consisting of I, all of Gᵢ, and R−tᵢ from Gⱼ has energy at most tᵢrᵢ+(R−tᵢ)rⱼ+tᵢ(R−tᵢ). Its assumed lower bound yields, for every distinct i,j,

    (1−bᵢ)zᵢ+bᵢzⱼ ≤ bᵢ(1−bᵢ)+δ,  where δ=1/2000 ≥ ε/R².

Set η=1/32. Suppose all bᵢ≥η. Their sum bound then ensures bᵢ<1. Put m=max(0,v−δ). All directed inequalities imply bᵢ≥m. Subtract v, divide by 1−bᵢ and sum over a directed 3-cycle. With uᵢ=zᵢ−v the sum of the left sides is at least ∑uᵢ/(1−m). The sum of the right sides is at most 1−9v/2+δS, where S=2/(1−η)+1/(2η). Indeed 1/(1−b)≥3/4+9b/4 by (1−3b)²≥0. For the error term, the maximum of ∑1/(1−bᵢ) subject to bᵢ≥η and ∑bᵢ≤1 occurs at a permutation of (η,η,1−2η), by monotonicity and convexity. Combining the bounds, using 0≤v−m≤δ and 0≤1−9v/2≤1, yields

    ∑zᵢ ≤ 1−5v/2+9v²/2+δ(1+S).

The discrepancy from the true lower bound before the error is F(s)=1−7s+11s²−18s⁴. This polynomial decreases on [0,1−1/(10R₀)] and its minimum exceeds δ(1+S). This excludes the interior case.

Choose i with bᵢ≤η. The directed inequalities and zⱼ≥0 give zᵢ≤η+δ/(1−η)<2(127/1000)². Hence s<127/1000. The other two z-values sum to at least 2−7(127/1000)−η−δ/(1−η)>1+2δ/τ for τ=1/50. If both remaining b-values were at most 1−τ, their z-values would sum to at most 1+2δ/τ by their directed inequalities toward i. Some b is therefore greater than 1−τ. Its group has mass below τR. Both other groups, say a and b, have masses at least (1−τ)R, with

    r_b ≥ 1/(50R) − R(τ+δ/(1−τ)).

Here p≤(2+τ)R. Start another half with all of I′ and all of G_b. It lacks R′−t_b≤2τR. Add this remaining mass anywhere with unused capacity. The added unordered energy is at most (R′−t_b)/2, as the final half has mass 1/2. Therefore t_b r′_b≥1/50−ε−τR. This right side is positive and t_b≤R, so r′_b≥(1/50−ε)/R−τ.

The union of G_a and the two opposite hexagon sites priced by r_b and r′_b is independent. Its mass is at least

    (1−2τ−δ/(1−τ))R + (1/25−ε)/R − τ.

The expression decreases up to R₀ and its value there exceeds 419/1000. The original independent-set upper bound is 2/5, a contradiction. Both halves used genuine physical capacities, so scaling proves the claimed all-weight bound.

The exact scalar comparisons are reproduced by running `python3 verify-pole-301-uniform-margin.py`.
