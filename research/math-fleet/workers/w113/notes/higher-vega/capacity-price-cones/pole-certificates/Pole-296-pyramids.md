# Full-dimensional pieces of unrestricted Vega16 representative 296

Ten full-dimensional cells in the physical pole cone with owner I=27136 and eligible set U=0 satisfy the sparse-half bound 1/50 for all their real weightings. They are normalized fifteen-dimensional pyramids, each formed by joining one facet to the common physical vertex with primitive weights (0,1,2,0,1,0,2,1,3,3,3,3,1,3,0,2). This is the original price-forest representative 296. The ten verified cells are part of an 18-piece facet decomposition.

The supporting rows are numbered in the order of the sixteen coordinate inequalities followed by the retained inequalities in pole-physical-skeleton-input.json. The verified row numbers are 6, 7, 15, 25, 29, 30, 31, 32, 34 and 35. For example rows 6, 7 and 15 cut out the physical coordinate facets w6=0, w7=0 and w15=0; the apex has positive mass at all three sites. The largest checked pyramid has 1,467 distinct physical generators. Rank modulo 1009 proves every checked cell has dimension fifteen after normalization.

The certificate assigns one or more explicit half-selection tables to the generators of each pyramid, with positive integer weights. A table fills an entire pole and assigns the remaining mass to core sites by its specified rule. The verifier reconstructs the doubled physical selection z at every generator, checks each coordinate against twice its original capacity, and checks that the total is the original total mass W. It then computes the matrix product directly on the actual sixteen-site graph. For every pair i,j it proves

    25 sum_k c_k z_i(k)^T A z_j(k) <= 4 W_i W_j sum_k c_k.

Here A is the original adjacency matrix and c_k are the integer table weights. Taking an arbitrary nonnegative combination of physical generators preserves capacity and half mass for the interpolated selection from each table. Expanding the preceding inequalities proves the weighted mean unordered energy is at most 1/50, and hence at least one genuine physical selection meets that bound. The readback verified all 4,046,802 polarized inequalities on the ten cells.

Run `node verify-pole-296-pyramids.mjs` with the neighboring projection and physical source files. Its JSON output is pole-296-pyramid-replay.json. The general weights in the other eight facet pieces still require certificates.
