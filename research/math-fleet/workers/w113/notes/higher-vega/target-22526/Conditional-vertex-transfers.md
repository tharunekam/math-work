# Conditional half-selector transfer between neighboring physical pyramids

The closed price domains on mask 22526 with local index pairs (668,1026) and (668,2048) both satisfy the unordered sparse-half bound 1/50 for arbitrary physical real weights in the domains. They add three physical price cones beyond c45ca6903793ed6d0fdcbad69727933e294edf44, reaching 76 of 81 symmetry representatives and 142 of 150 physical cones. The five residual representatives are (668,0), (668,2), (668,34), (668,2050), and (1248,272). A successful whole original domain includes every boundary point of its cone.

The actual two-domain replay checks 53 complete pulling pyramids, 590 half tables and 392,837 original-graph polarizations, including 2,108 negative off-diagonal entries paid by diagonal dominance or integer square completion. Its independent invocation is `node replay-price-faces.mjs transfer`.

## Replacing one original vertex

Two 213-ray pyramids of the first domain share 212 normalized primitive rays. Start with a portfolio for the old pyramid. Conditional on its positive table t, keep exactly the same half at every retained vertex. Select a feasible half on the new vertex by a conditional finite probability distribution. This only splits the positive weight of t among its possible extensions. Consequently the common principal submatrix of the normalized mean gap is unaltered apart from the global normalization. Every new self and cross coefficient is linear in these conditional probabilities. In the pricing LP a dual row combination specifies a linear objective for each old table separately, so choosing the best new endpoint can be done independently for each table.

The production routine generates whole tuples of conditional endpoint choices, rationalizes their convex weights, decodes every new half integral, and checks the complete enlarged quadratic form using the original physical adjacency. Its output for the concrete replacement has 31 positive tables, 62 genuinely checked Schur pivots and 184 negative off-diagonal entries. This fixes the full region even though the previous direct unconstrained price search stalled. A separate geometric subdivision also closed those 213 rays in 12 smaller pyramids.

`transfer-price-vertex.mjs` exports `extendOneVertex(donorRays,targetRays,donorPortfolio,neighborMasks,options)`. The donor should be in original physical integer endpoint form. The target can retain any nonempty subset of the donor rays and add just one new vertex. Returned proofs are checked for every capacity, exact half mass and the quadratic form, then the independent registered replay reconstructs the signed original domain and every face. The numerical LP supplies proposals.

## Exact physical symmetry

Two 188-ray pyramids of the second domain are carried to each other by the genuine reflection of mask 22526. After checking the permutation preserves each original adjacency and sends the entire primitive ray set bijectively, permute every endpoint's full-mask and pivot, the order of ray indices, any diagonal scales and any elimination indices. All 29 concrete tables, 94 negative mixed terms, and 17,766 coefficient comparisons pass independent original re-evaluation. The source of this transport is `price-vertex-symmetry.mjs`.
