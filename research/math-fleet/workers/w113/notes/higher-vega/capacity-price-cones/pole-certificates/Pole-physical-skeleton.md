# Physical boundary edges of the unrestricted Vega16 pole cones

For each of the original price-forest representatives 296–300, every normalized weight on every edge of its physical polytope admits a half of unordered energy at most 1/50. The union of these one-dimensional faces includes 534,962 edge records and 45,816 vertex records before identifying shared faces. Representative 301 already satisfies the bound on its entire closed polytope by the separate proof at 95b3b05893d64f2ff53df81853dc8db484058884.

| Forest representative | Eligible mask | Physical vertices | Physical edges | Physical edges certified |
|---|---:|---:|---:|---:|
|296|0|5,237|58,699|58,699|
|297|7|5,030|59,171|59,171|
|298|63|14,367|170,309|170,309|
|299|192|5,638|66,731|66,731|
|300|199|15,544|180,052|180,052|

The source is the physical sixteen-coordinate cone of the 302-orbit forest at 257a0922e492ab0989241063150ef18383086b15. Its owner is I = 27136. The verifier constructs the actual adjacency matrix, enumerates maximal independent sets, and rebuilds the original linear rows. A positive-integer Farkas dependence proves each row discarded by the preliminary simplification. Homogeneous double description then generates the primitive rays from the coordinate rays. Two rays span an edge after normalization precisely when the face defined by their common vanishing inequalities contains no third ray. Both incidence tests use the full physical coordinates.

At a ray w with total mass W, select the entire exterior independent set I or its complementary exterior independent set 38144, a subset of the eight core sites, and at most one fractional core site. The verifier doubles the selection to an integral vector z satisfying 0 ≤ z_i ≤ 2 w_i and sum z_i = W. Write Q(z) = sum over edges of z_i z_j, and D = 2W² − 25Q(z). The desired energy inequality is D ≥ 0. Adjacency-matrix evaluation rechecks each returned physical vector.

For two such choices at rays a and b, linear interpolation of capacities and selections preserves feasibility everywhere between them. With C = 4 W_a W_b − 25 z_a^T (adjacency) z_b, the homogeneous residual is D_a s² + C s t + D_b t². Its exact nonnegativity for s,t ≥ 0 follows when C ≥ 0 or C² ≤ 4D_aD_b. Every accepted spanning interval passes this test. If the individually cheapest choices fail to interpolate, the verifier searches for a common pole, subset and pivot policy at both endpoints. The remaining intervals split at the interior ray a+b, with the largest required subdivision depth four. Adjacent certified subintervals each provide the required physical half at their shared endpoint.

Run `node verify-pole-physical-skeleton.mjs` alongside pole-physical-skeleton-input.json. The output equals pole-physical-skeleton-replay.json. The calculation concerns all weights along the listed faces, including nonrational weights. Higher-dimensional faces of representatives 296–300 remain part of the unrestricted problem.
