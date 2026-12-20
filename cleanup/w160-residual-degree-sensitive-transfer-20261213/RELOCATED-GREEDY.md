# W160: single-position relocation certificate

2026-12-13. Continuation of TRANSPOSED-GREEDY.md at ded51fffa0b1a74e5d1f90469dcf568f4d803ab2. Hosted run 49167144914, job 151249209061, reproduced the 79 certificates and all 31 compiler axiom reports (propext, Classical.choice, Quot.sound). Original graph, catalogue, repaired point source, strip theorem and attribution unchanged.

For each of the 283 still unresolved triangles, start with the repaired-fraction ordering and remove one vertex at index i, reinserting at j (indices zero-based, |i-j| >= 2). Adjacent swaps were already searched. Search by increasing displacement, then increasing i, then negative and positive displacement. Any permutation is eligible for the original greedy strip argument; no new assumption about the original graph is needed.

Exact search: 59,316 orders, 97,060 fan checks, one new complete triangle (0,12,256), move (11,6), 282 unresolved. The existing separate direct prefix/area/stationary-face determinant auditor checked one complete area, 10 feasible vertices, four reconstructed slack matrices, 28 stationary-face systems (13 positive stationary solutions), all passing. Witness blob 153ad3e720ef3d46ac16e6e5db16533fcbac0ceb, commit e6962d1788b5f5189c39be9de92362b9093ddb9b. Verifier commit e1501fa1ef1e6c778fa4527193a74f237a5587b3. Existing workflow extended at ed9ad5b5f3503cae7f392fef0e3975a616a14bc0; hosted replay pending.

The disjoint catalogue lower bound rises from 17,142,350 to 17,142,351, conditional on independent owner review. Original registered whole-cell coverage remains 991/1006; no new Lean declaration or root acceptance claimed. Independent review requested via existing PR #813; preserve original authorship.
