# Pricing the positive-residual excess charge with its linear and quadratic caps

For a weighted bipartite tournament at threshold one let W_B⁺ be the portion of W_B=Σ_B p_v e_v(A−U_v) from incoming A vertices with r_i>0. The residual price J_B=Σ_{i→v}p_i p_v r_i e_v satisfies J_B≤R W_B⁺ whenever the contributing residuals have common upper bound R. Always take R=1. At the stationary limit one may take R=min(1,√(2Z_B)) since r_i²≤2I_i≤2Z_B. In a three-versus-six marked configuration the six-mark part B has exactly one excessive vertex x. If its mass is g then one can also take R≤1−g for this J_B, since U_i≥g for every i→x, and g≥T_B/(A−1).

OVERFLOW_RESOURCE.md gives J_B²≤β W_B⁺ with β=(A−1)(D_A−D_A²/Z_A). The positive-residual version follows by restricting the first weighted Cauchy to r_i>0. Combine these two allowed regions. For coefficient a≥0 and cost c>0, with R>0,

    aJ_B−cW_B⁺ ≤ β ×
      0                         when c≥aR,
      (aR−c)/R²                when aR/2≤c≤aR,
      a²/(4c)                   when c≤aR/2.

For R=0 the upper bound is zero. To prove it, when β>0 insert W_B⁺≥max(J_B/R,J_B²/β). The linear branch ends at J_B=β/R. On the quadratic branch the maximum is either at this endpoint or at the vertex aβ/(2c), according to the indicated cost comparisons. At β=0 the charge vanishes. The result permits the re-priced stationary rows to take zero variance allowance whenever their linear cost already covers all outgoing contributions. The cost reserved separately for W_B⁰ and the two-sided excess inequality is unaffected.

There is a second source-level bound. Put Y_i=Σ_{i→v}p_v e_v. For r_i>0, Y_i≤(A−1)(1−r_i). Therefore
    aJ_B−cW_B⁺ ≤ (A−1)Σ_i p_i(a r_i−c)_+(1−r_i)
               ≤ (A−1)(a−c)_+(Z_A−D_A).
This variant uses the same positive-source cost and may be intersected with the preceding two-cap result. The formulas apply with the parts interchanged.

With six opposite marks in the three-mark problem, all seven nonempty three-bit labels occur on the small side, with exactly one unmarked label t. No other vertex there can be excessive, and the positive-excess theorem gives T_small>0. On each big marked coordinate j the number of its small marked predecessors is exactly 2+1_{j∈t}: among the seven labels exactly three send to j, and deleting t from the marked set removes one precisely when j∉t. Thus the sum Λ=Σ_{j∈t}p_j simultaneously occurs as the excess incidence consumption above two on the big marked columns and as the total big marked mass into the sole excessive small vertex. One has W_small≥T_small Λ and J_small≤T_small(1−p_t)Λ. These are structural sharpenings specific to six opposing marks.

Run `node verify_capped_excess_price.mjs` for 5,728,800 exact integer feasible-charge and price tests across all three regimes at R=1. Scaling J and the two coefficients reduces a general positive R to this case. No numerical stationary threshold is claimed from the sharper prices alone.
