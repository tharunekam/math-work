# W160: disjoint extension of the direct affine triangle catalogue

2026-12-14. Scope: PR #813, triangles (0,j,k) with j=21 or 22 and j<k<524. The earlier 804 completed sample triangles and 62 weighted/subdivision additions were all in j=1..20. Original graph, rational capacities, reference selectors, complementary pairs and rounding remain attributed to their original contributors; this is only a support certificate.

Pinned inputs (Git blobs): ResidualPairs.lean 37fe5529810407acac306edff43554329c0faf57, ResidualSelectors.lean 55fe6692c96e865006b1b08ab8cbc205fe1f4dfe, origins.json b1978ab833a5e11e85b2a9f3a5b19b635a6b4291, graph-audit.json ef3f1feb4972d4ad9a0465de1addb720d15e6273.

Exact signed Schur classification of all 1003 triangles found 973 covered by the original individual-selector census, zero additional equal complementary pairs, and 30 not covered by either. Independently reconstructed the 27 individual and 4 paired matrices for each of these 30 using the adjacency matrix, and obtained explicit rational negative stationary-face witnesses for every one of the 930 matrices (3732 face tests, fraction-free Bareiss). This independently establishes disjointness from the two global earlier certificates, not failure of arbitrary sparse halves.

The new affine search applies DIRECT-UNDECIDED.md: for a full subset S and fractional pivot p outside S, choose h_i=c_i on S, h_p=1/2-sum_S c_i, zero otherwise. Both h and c-h are feasible on the entire region when their affine constraints hold at its three vertices. Copositivity of any nonzero nonnegative weighted sum of their slack matrices proves one of the two has ordered energy <=1/25. If no tested selector works at the parent, subdivide into four closed midpoint triangles. Complete finite rooted partitions prove full coverage, including boundaries. Use floating-point ranks only to select up to 128 candidates; all acceptance tests are exact BigInt. The separate matrix/determinant audit reconstructs dyadic barycentric vertices and tests all seven stationary supports using the minimal-support argument from DIRECT-UNDECIDED.md. 

Results: all 30 complete, 20 whole parent certificates and 10 split parents; 60 leaves, 70 tested regions, 631634 ranked candidates, 1376 exact candidate checks, 180 feasible vertices, 420 stationary face tests, 226 positive stationary systems, 4 weighted leaves. No discrepancy. Conditional on previous census accounting, catalogue lower bound increases from 17143038 to 17143068 of 23842524. Registered whole-cell baseline remains 991/1006. These are exact computational certificates, not new Lean kernel declarations or a root solution.

Previous hosted run 49237649321, job 151476283518: success, all 31 printed axiom reports inspected and exactly [propext, Classical.choice, Quot.sound]. The audit logged 1935 vertices and 4515 faces for the previous 405 parents. New hosted replay added to existing workflow, independent owner review required.

Reproduction (P=directory of this packet; PAIR, SELECTORS, ORIGINS, GRAPH are original pinned sources):
```sh
node "$P/verify-new-band.mjs" "$PAIR" "$SELECTORS" "$ORIGINS" "$GRAPH" 21 22 > baseline.json
cmp baseline.json "$P/NEW-BAND-BASELINE.json"
node "$P/audit-new-band-exclusion.mjs" "$PAIR" "$SELECTORS" "$ORIGINS" "$GRAPH" baseline.json > exclusion.json
cmp exclusion.json "$P/NEW-BAND-EXCLUSION.json"
node "$P/verify-new-band-affine.mjs" "$PAIR" "$GRAPH" baseline.json > affine.json
cmp affine.json "$P/NEW-BAND-AFFINE.json"
```
