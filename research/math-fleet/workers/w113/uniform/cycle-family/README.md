# Balanced induced pentagons in the registered Vega13 C00 cell

Of the 1,287 five-subsets, 66 induce a five-cycle. Exactly twenty of their balanced boundary capacities c have the property that (1−t)c+t u belongs to the registered all-low case for every 0<t≤1, with u uniform on the thirteen vertices. Flat index i is bit i. In base-2048 counting lanes the native certificate checks all subsets, induced pentagons, admitted pentagons, and mask mismatches. The counts are 1,287, 66, 20, and zero. The theorem VegaCycleCensus.exact_family has no axioms.

| Representative mask | Full graph orbit size | All admitted masks in the orbit |
| ---: | ---: | --- |
| 242 | 4 | 242, 1140 |
| 481 | 8 | 481, 1825, 2850, 4450 |
| 482 | 4 | 482, 1826 |
| 1264 | 4 | 1264 |
| 2226 | 8 | 2226 |
| 2465 | 8 | 2465, 5409 |
| 2466 | 8 | 2466, 5410 |
| 2849 | 4 | 2849, 4449 |
| 3248 | 8 | 3248 |
| 6433 | 4 | 6433 |
| 6434 | 4 | 6434 |
| 7312 | 2 | 7312 |

The graph automorphism group is dihedral of order eight. Individualizing the ordered pair (0,5) and refining vertex colors separates all thirteen vertices. The independent verifier tries all 156 images of that pair and checks every adjacency of each resulting permutation. Every graph orbit of induced pentagons has an admissible representative. Only the identity preserves the whole admitted subset, so the twenty labeled rays are inequivalent under graph symmetries preserving the registered chamber.

The original 38 base rows and five low rows suffice for the affine tests. Each center has to satisfy the weak closure of every row at t=0; a negative endpoint slack stays negative for all sufficiently small positive t. Conversely uniform satisfies every required strict row, so interpolation is strict wherever required for t>0. All five low rows have strict slack at both ends on the twenty admitted rays. Rejections occur only on the three exterior comparisons, the total core constraint, and the five low-pair rows. The original ordered full-energy coefficients are 2/5, d/65, and 56/169, with 20≤d≤23 on the admitted family, so every full ray respects the strict energy guard.

All 177 independent supports are checked. A set meeting a balanced cycle in k vertices and containing l total vertices has mass (1−t)k/5+t l/13. For each admitted support at least one set attains k=2 and l=5, giving exact maximum 2/5−t/65. In the open interval the number attaining this maximum is two on mask 1264, three on twelve supports, and four on seven.

The corresponding unordered half optimum tends to 1/50 at the cycle endpoint. The direct selector interpolation gives a feasible half with unordered cost strictly below 1/50 at every positive t. Ten endpoint witnesses attain the boundary optimum, and 76 endpoint witnesses attain the uniform optimum. The smallest mixed ordered coefficient between these two finite pools is 1/52 for nineteen supports and 3/130 for mask 1264. The uniform ordered coefficient is 6/169. Both witnesses for each support are in the machine-readable records.

Run `python3 -S classify.py H1Bridge.lean cycle-classification.json` and `node crosscheck.mjs H1Bridge.lean crosscheck.json` against H1Bridge SHA-256 779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3. The Python ledger includes all 43 boundary row numerators and 177 intersection sizes even for rejected cycles. The independent JavaScript reader validates each matrix row against the original bridge and retains the full independent mass data for every admitted support. The native Lean source imports the prior C00PrimitiveGuard object, pinned in native.json, and needs only the Lean prelude.
