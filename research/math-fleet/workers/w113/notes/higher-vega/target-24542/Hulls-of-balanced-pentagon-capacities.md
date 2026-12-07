# Balanced pentagon capacities in all 94 original exceptional regions on support 24542

Fix the original twelve occupied Vega sites numbered 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12 and 14. Fix any of the 94 representative exceptional regions defined by a maximum independent set and the signs of the original price choices. Inside this region take all normalized capacities whose positive support is an induced complete blow-up of a five-cycle with equal total weight in each of its five independent parts. **Every point of the convex hull of these capacities has a feasible half of unordered energy at most 1/50.** The same result holds on every physical image of each representative.

A mixture can give positive weight to sites that belong to different pentagons, so certification of every individual balanced blow-up leaves mixed edge costs to check. For each region the certificate gives two physical half selections on every corner. Interpolate each selection using the same coefficients as the capacity mixture. Mass equality and the coordinate bounds are preserved. The average of their two edge energies satisfies the target quadratic inequality on every nonnegative combination, which implies that at least one interpolated half satisfies it.

The proof enumerates all 4,096 supports of the twelve-site graph and identifies 164 induced supports of this form, contained in 26 maximal supports. For each maximal support, equality of the five part masses gives a product of simplices. Intersecting this product with the defining inequalities of an original price region gives a polytope. The exact intersection vertices over the 94 regions have 752 appearances and 123 distinct primitive vectors. Their union within a region spans exactly the convex hull in the statement.

For two primitive capacity vectors v and w with masses S and T, let y₁,y₂ and z₁,z₂ be the two doubled half vectors. With A the original adjacency matrix, the independent replay verified

```
25 ( y₁ᵀ A z₁ + y₂ᵀ A z₂ ) ≤ 8 S T .
```

All 3,978 mixed controls passed with integer arithmetic, including 3,495 equalities. The replay reconstructs the physical supports and all vertices from the original signed regions, verifies every box and mass, and computes the polarizations directly from the two stored half vectors. The resulting theorem is conditional on membership in the stated convex hull. The unrestricted results on complete original price regions have separate coverage counts.

Reproduce from this directory with `node verify-balanced-hulls.mjs`. The [endpoint table](balanced-24542-root-hulls.json) gives the two assignments on each corner. The [independent native output](balanced-24542-replay.json) records the exact counts. The shared intersection code was registered with commit `a41e56a3b0cfb3a059bb256e2f362780f3c1f47e`.
