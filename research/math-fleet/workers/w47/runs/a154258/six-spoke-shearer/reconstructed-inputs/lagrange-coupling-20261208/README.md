# Lagrange-coupled mandatory pair supports (independent lane)

Immutable input freeze: 26aeaea1e1aa9d4e6d16513c818fcfe9df1507a8, mixed-model-inputs.json, weighted-pair-census-02/09/11/14.json and new-pair-common-residue-20261207/safe-padding.js. This is a finite conditional model refinement, not a root proof, new Lean check or revision to the active foreground characteristic census.

Let M be the signed matching polynomial of the support count vector and grid. For a mandatory pair e, the negative derivative is M(U minus e), on four complementary coordinates. A uniform positive lower bound lambda_e is the complement grid minus the sum of single-event terms using coordinatewise caps. Check all complements of order at most four positive. Therefore M + sum_e lambda_e*(A_e+B_e) is coordinatewise nonincreasing in pair capacities; it remains nonincreasing in higher capacities. It suffices to minimize on the original independent upper hulls, keeping the same 42 higher-support budget. Let V be the minimum of this penalized polynomial. The Gray vertex traversal enumerates all original pair endpoints and checks the unpenalized minimum against the frozen census. For these tested rows the two opposite phases have identical upper polygons and grid at the fixed baseline loss.

Let J_e bound the four combined coordinates of pair e: for each known prime take the minimum of its two-phase independent total maxima and its verified common-residue bound (when available), plus twice the unknown residual cap. Each prime is charged at most once. The true joint count vectors obey the constraint sum(A_j,B_j,A_k,B_k) <= J_e. Then M_j+M_k >= 2 V - sum_e lambda_e J_e. This follows by adding the two penalized lower bounds and using the joint constraints. It requires no constant-sum hypothesis on the hulls and retains allocation-dependent costs rather than discarding them in a separate minimum-padding bound.

Singleton orientations: for each phase choose a permitted loss, restrict to the intersection with the fixed baseline grid, and check all complements of order <=4 still pass the single-event positivity check. At fixed event counts the derivative in a singleton size is the matching polynomial on five complementary coordinates, at most the full product by the distinguished-coordinate recurrence and nonnegative smaller complements. Increasing sizes from the intersection to the baseline can thus raise M by at most the difference in full grid sizes. Deduct at most the lost cell count for each phase. The common-residue bound survives restriction. All orientation choices were enumerated. A positive bound for either single phase or the sum suffices; the displayed score is max of the two doubled single-phase lower bounds and the joint lower bound. This score is only a positivity certificate, not a lower bound for the sum or a natural density.

## Exact numerical test, 2026-12-08 UTC

The unpenalized Gray traversal reproduced all four previous next-budget minima exactly. For opposite phase pairs (j,k), the exact joint objective 2V-sum(lambda_e J_e) at fixed baseline loss is positive in every tested row:

| Case | Parity | Budget | Baseline single-phase minimum | Coupled joint minimum at baseline loss | Covered orientation scenarios | Endpoints per phase pair |
|---|---|---|---|---|---|---|
| 6 | even | 30 | -3107990601 | 1856833362 | 40/280 | 32768 |
| 33 | odd | 31 | -2771801484 | 75310119811 | 1/5 in each of (1,4),(2,5) | 221184 |
| 40 | even | 30 | -14101979274 | 44151334668 | 120/720 | 147456 |
| 54 | even | 30 | -1154882437 | 14831819938 | 120/720 | 368640 |

Worst orientation scores respectively -6215981202, -5543602968, -28203958548, -2309764874. No new uniform tuple claimed. Total 991232 pair endpoints and 1730 orientation scenarios (282 covered). The unbounded root is open. The optimization code and complete per-phase receipts should be archived alongside this note; this note records the mathematical argument and observed exact results even if the initial guarded tree write failed. Next improve by solving distinct actual loss grids directly instead of charging the full lost-cell penalty. Existing characteristic-model work is in foreground custody.
