# Physical half portfolios with signed mixed controls

The original verifier already checks scaled diagonal dominance of the exact residual matrix on a physical cone. The new price search uses those inequalities directly for charts of arbitrary site count. For residuals R_ij, remove every positive off-diagonal entry to obtain a symmetric matrix C. If x has strictly positive coordinates and Cx is coordinatewise nonnegative, then for arbitrary real z

    zᵀCz = Σ_i (Cx)_i z_i²/x_i + Σ_{i<j} (−C_ij) x_i x_j (z_i/x_i−z_j/x_j)² ≥ 0.

For nonnegative z, the removed terms in zᵀRz are also nonnegative. The original physical convex interpolation therefore has an averaged sparse half. In the checker the positive vector has coordinates proportional to the chosen integer scaling divided by the primitive mass of each vertex.

For every center index i, the scaled diagonal constraint is equivalent to imposing the corresponding inequality on every selection of its negative neighbors. The separation routine evaluates every pair under the present lottery and adds violated subsets to the weight game. It ranks available physical half policies by the dual and can ask the physical endpoint oracle for further candidates. The rational recovery step preserves near-active constraints and requires an exact integer confirmation using every diagonal and every negative off-diagonal. The original physical checker recomputes its own matrix and signs from the actual selectors.

One genuine chart in signed cone 13, the two successive opposite facets numbered 0 and 12, contains 125 distinct corners. The resulting four original greedy policies have integer weights (34,483,432,51). Four mixed residuals are negative. Their full diagonal comparison succeeds. This chart reduced the open frontier of its original enclosing signed cone from 37 pieces to 36. Independent native Node 24.22.3 checked the 3,424 original root rays and all enclosing charts, including 3,953,432 controls. A second observed chart in signed cone 148 on facets 55 and 38 has 295 corners; its two policies satisfy a diagonal certificate with six negative mixed residuals.

Run `node replay-scaled-star.mjs` to regenerate the 125-corner lottery. To replay the enclosing geometry directly from the stock physical constraints, run `node verify-scaled-star.mjs checkpoints/root-13.json scaled-star-13-0-12.json`. The 295-corner record is retained independently of its surrounding root's ongoing geometric search.
