# W160: exact piecewise affine selector subdivision

2026-12-13. Scoped support of PR #813, extending WEIGHTED-MIXTURES.md. Preserve original Vega16 graph, capacities, original optimum and complementary selectors and their attributions. This is not a registered-cell or root proof.

## Mathematical lemma

Let each assignment s of feasible endpoint halves define an affine feasible half at physical barycentric coordinates x on a simplex. Let M_s be its symmetric slack matrix, so x^T M_s x = 1/25 - B(U_s(x),U_s(x)). All three alternatives at endpoint i have the same positive common denominator D_i. The exact integer matrix A_s = 25 D M_s D (D diagonal with entries D_i) is used in the computation. For every x>=0, sum x=1, set y=D^{-1}x and normalize by its positive sum. Then the sign of x^T M_s x is the sign of y^T A_s y, even after normalization. Thus it is sufficient to cover the entire standard simplex in y coordinates, not just physical midpoint samples.

Take a triangle with nonnegative integer column vectors u,v,w having the same positive coordinate sum. These represent vertices after dividing by that sum. Its four closed midpoint triangles have columns
(2u,u+v,u+w), (u+v,2v,v+w), (u+w,v+w,2w), and (u+v,u+w,v+w).
Their union is the entire parent triangle: in parent barycentric coordinates, either one coefficient is >=1/2 (a corner triangle), or all are <=1/2 (the central triangle, whose barycentric coefficients at the three edge midpoints are 1-2 times the opposite parent coefficient). Boundary overlaps cause no issue. Each child has a common doubled column sum.

For each leaf with column matrix C, if some assignment s has copositive C^T A_s C, then every point in that leaf has a feasible half of energy <=1/25. A finite tree with all four children at every internal node and a valid assignment at each leaf covers the entire parent by induction. Different assignments can be used in different leaves; no continuity of the choice is required. The same lemma would allow a nonnegative mixture of assignment slack forms per leaf, by the previous weighted theorem; that stronger search was not performed.

## Exact computation and independent verifier

Inputs pinned at 240d0390830f6128c257e9838e55c47401e17b78, except original graph audit at 5fea72e026cb2478884322aa310bc4f8d81a6fcd. Original input blob SHAs are listed in WEIGHTED-MIXTURES.md. Previous witness blob b4a4e004b683479ebe094d493ae0e973e1c205c0. New verifier blob 2fe9b115760b83b97ceddaaba9c1b9cba71a1a10; complete census and witness blob 161d3af877e0eb6a7ee46887c5072c2364538160.

The exact BigInt calculation reproduces the previous sample: 10,250 total, 9,379 individual, 5 paired, 61 previously certified by weighted mixtures, leaving 805. All 805 were searched through midpoint depth three, with 14,357 recursive node visits including repeated shallower searches. Each accepted leaf uses one of the original 27 assignments and the exact signed Schur criterion. There is one new triangle, (0,16,313), with full tree [1,[12,[12,14,12,15],1,12],1,1]. The independent verifier checks all ten leaves, reconstructing numerator vectors and denominators directly, accumulating all original 41 graph edges, and testing every nonempty stationary face by exact bordered determinants. No discrepancies. The resulting lower bound is 17,142,234 distinct catalogue triangles; 804 failures in this sample do not imply noncoverage. No new registered whole-cell coverage (991/1006 last verified). Executed in a JavaScript engine with BigInt; standalone Node hosted replay and independent owner review pending.

    node verify-subdivided-triangles.mjs ResidualPairs.lean ResidualSelectors.lean origins.json graph-audit.json weighted-mixtures.json > replay.json
    cmp replay.json subdivided-triangles.json

## Verified prior native receipt

Run 49135740368, job 151148952599, checked exact head 240d0390830f6128c257e9838e55c47401e17b78 and completed successfully. Actual logs show the weighted replay cmp and compilation/fresh import of WeightedMixture. All 31 actual compiler axiom reports inspected, including weighted_energy_select, weighted_sparse_half and weighted_triple_select; every report contains exactly propext, Classical.choice, Quot.sound. Artifact ZIP SHA256 f5ea7629e5fa09e32863155946d7da40ade20991865cfbf1375cd569d325e154 (archive not extracted). This is internal native support acceptance, not upstream proof or public credit.
