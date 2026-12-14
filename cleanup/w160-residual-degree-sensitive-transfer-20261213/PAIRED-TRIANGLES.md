# W160: complementary affine pairs on triangles

2026-12-13. Extension of OPTIMAL-TRIANGLES.md; the Vega16 graph, original rational capacities, original optimum selectors, complementary pair construction and rounding remain attributed to their original contributors. This is a support result only, not additional registered whole-cell coverage.

## Mathematical theorem

For capacities w_i and two feasible halves u_i,v_i with u_i+v_i=w_i, choose an orientation at each vertex (swap u_i,v_i if desired). At barycentric weights x_i>=0 summing to one, U=sum_i x_i u_i and V=sum_i x_i v_i are feasible complementary halves for w=sum_i x_i w_i. Let B denote the original ordered-edge bilinear energy and L=1/25. Define the paired slack matrix M by M_ij=2L-B(u_i,u_j)-B(v_i,v_j). By bilinearity, x^T M x=2L-B(U,U)-B(V,V). If M is copositive, at least one of U,V has energy <=L throughout the hull. The successful half may change with x; it need not be a single affine selector valid everywhere. This is a sufficient certificate, not a necessary condition for existence of sparse halves.

On a triangle, use the signed Schur criterion from EXACT-TRIANGLES.md with the paired diagonal slacks and cross excesses. For integer numerators of denominator n_i, multiply the matrix by 25 and apply diagonal congruence with diag(n_i). Its diagonal is 2*n_i^2-25*(ordered energy of integer u_i + ordered energy of integer v_i); its off-diagonal is 2*n_i*n_j-25*(ordered cross energy of matched integer halves). Congruence preserves copositivity. The four relative orientations suffice because simultaneously reversing all pairs preserves the matrix. Every diagonal is nonnegative; first reject invalid two-coordinate restrictions. If at most one off-diagonal excess is positive, those restrictions suffice. Otherwise choose a pivot incident to both positive excesses p,q; its diagonal a is positive by the pair tests. Complete the square and use the two-variable criterion for the Schur matrix with slacks ab-p^2, ad-q^2 and excess ar+pq. This is necessary as well because for nonnegative y,z the minimizing pivot x=(p*y+q*z)/a is nonnegative.

## Exact executed census

Input blobs: ResidualPairs.lean 37fe5529810407acac306edff43554329c0faf57; ResidualSelectors.lean 55fe6692c96e865006b1b08ab8cbc205fe1f4dfe; origins.json b1978ab833a5e11e85b2a9f3a5b19b635a6b4291; graph-audit.json ef3f1feb4972d4ad9a0465de1addb720d15e6273. Code blob 477990bfbaaba2d568e258e1bd34879f14e4826a; output blob e6f2f670b8538d10bdc7a0d4b40c81737adb6c3d. The code ran on these source bytes using exact BigInt arithmetic. It checks every pair mass, capacity, original-selector feasibility and paired slack, tests all 23,842,524 unordered catalogue triangles and all four relative orientations when necessary. Every paired positive is also tested against all 27 possible original individual-selector assignments (with exact two-coordinate pruning and signed Schur tests). Every 997th added witness and the first are independently checked via direct graph-edge accumulation and all bordered stationary-face determinants; 49 checks, zero mismatches.

Paired certificates: 11,242,679 triangles (11,273,847 pass common pairwise orientation restrictions). Of these, 47,922 fail the fixed three-choice individual-selector test. Union with the previously replayed 17,094,250 individually certified triangles is **17,142,172**. Example center indices (0,4,217), orientation (0,0,1), diagonal slacks (2468300,39926600,21201600), signed cross excesses (-9943225,3638350,28654175). The full paired census is separate from the original registered cells and requires independent owner review and hosted reproduction. No new root or publication claim.

Reproduce:
    node verify-paired-triangles.mjs ResidualPairs.lean ResidualSelectors.lean origins.json graph-audit.json > replay.json
    cmp replay.json paired-triangles.json

## Predecessor native receipt

Run 49123069698, job 151108549189, head c1fc0fa2a59b7d4c423293cfb6b9d088f9762077, completed successfully. Actual logs reproduced 17,094,250 covered, 3,796,410 extra, 3,808 independent KKT checks. All 28 printed compiler axiom reports were inspected and list exactly [propext, Classical.choice, Quot.sound]. Uploaded artifact ZIP SHA256 in logs b80448fa0356aa383c01e5822d19b23cd558b36da01ec08d52c1c852aca0e9f8 (archive not extracted). Baseline whole-cell native coverage remains 991/1006 as last corroborated.
