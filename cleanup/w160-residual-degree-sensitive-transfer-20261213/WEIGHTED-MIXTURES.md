# W160: weighted mixtures of feasible affine selectors

2026-12-13. Scoped follow-up to PAIRED-TRIANGLES.md, not a registered-cell or root result. Preserve the original Vega16 graph, capacities, optimum selectors, complementary construction and rounding attribution.

## Mathematical argument

For each of two assignments of feasible halves at the vertices of a capacity simplex, affine interpolation gives a feasible half U(x) or V(x) at every barycentric x. This follows by coordinatewise nonnegativity and the capacity inequalities, and mass is 1/2 because the barycentric coefficients sum to one. Write L=1/25 and M,N for their symmetric slack matrices, M_ij=L-B(u_i,u_j) and N_ij=L-B(v_i,v_j). Bilinearity and sum x_i=1 give x^T M x=L-B(U,U), and likewise for N.

If alpha,beta>=0, alpha+beta>0 and alpha M+beta N is copositive, then for every x at least one feasible interpolated half has energy at most L. Otherwise both individual slacks would be strictly negative, forcing their positive weighted combination to be negative. The weights are global constants; the successful selector may change across the simplex. The two assignments may be unrelated (not necessarily complementary) and may contain individually non-sparse endpoints. This extends the equal-weight complementary-pair test. More generally the same argument applies to any finite nonnegative mixture with positive total weight. This is sufficient only; failure of tested weights does not rule out another mixture or sparse half.

For triangle verification, use the exact signed Schur test after multiplying the mixed matrix by 25 and applying diagonal congruence with the product of the two original denominators at each vertex. The code uses a single common denominator at each vertex for all three alternatives, so matrix entries may be added exactly without any incorrect scaling. Negative individual diagonal slacks are allowed before mixing. The independent verifier reconstructs the weighted matrix directly from all original graph edges and checks all nonempty stationary faces via exact bordered determinants, including singular faces via the minimal-support argument in OPTIMAL-TRIANGLES.md.

## Executed exact sample

Inputs pinned: ResidualPairs.lean 37fe5529810407acac306edff43554329c0faf57; ResidualSelectors.lean 55fe6692c96e865006b1b08ab8cbc205fe1f4dfe; origins.json b1978ab833a5e11e85b2a9f3a5b19b635a6b4291; graph-audit.json ef3f1feb4972d4ad9a0465de1addb720d15e6273. Verifier blob 66e4e44dfb4a4ff53591f1236db8ffc08ff8f608; witness output blob b4a4e004b683479ebe094d493ae0e973e1c205c0.

Exact BigInt sample: all triples (0,j,k) with 1<=j<=20 and j<k<524, i.e. 10,250 triangles. All 524*3 vertex alternatives checked for mass and capacities. 9,379 triangles pass the existing 27 individual-assignment tests, another 5 pass equal complementary-pair orientation tests, leaving 866. Test pairs of distinct assignments with weight ratios 1:1, 1:2, 2:1, 1:3, 3:1. 61 additional triangles pass; every new certificate was independently checked by direct edge accumulation and all bordered stationary-face determinants, zero mismatches. The output contains all 61 witnesses, with assignment indices in base three (most significant digit is vertex 0), weights and signed matrix coefficients.

Thus the prior replayed global union 17,142,172 increases to a rigorous lower bound of 17,142,233 catalogue triangles, assuming the same exact source inputs; not an exhaustive weighted census. Example (0,1,158), assignments (0,1,1) and (1,0,2), equal weights. The 805 remaining failures in this sample only exclude the tested pairs and ratios.

    node verify-weighted-mixtures.mjs ResidualPairs.lean ResidualSelectors.lean origins.json graph-audit.json > replay.json
    cmp replay.json weighted-mixtures.json

WeightedMixture.lean contains three new candidate lemmas: weighted_energy_select, weighted_sparse_half and weighted_triple_select. The latter takes the exact bilinear slack identity as a hypothesis rather than claiming a formalized general simplex expansion. Native acceptance and owner review pending.

## Prior native receipt

Run 49128442799, job 151125605206, head eb3223c05153f893a5de2ecf973a5dcbf707fdb0, completed successfully. Its actual logs reproduce the 11,242,679 paired triangles and 47,922 new certificates; the cmp against pinned paired-triangles.json passed. All 28 actual printed compiler axiom reports inspected: exactly propext, Classical.choice, Quot.sound. Uploaded artifact zip SHA256 ee2b2e6a76c3048f162f6dd442239450e8a4958ad4865842ce3cfe2916263b8e (archive not extracted). No new registered whole-cell or publication credit; last verified baseline 991/1006.
