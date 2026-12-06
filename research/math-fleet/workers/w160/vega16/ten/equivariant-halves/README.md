# Equivariant sparse halves on the W160 graph

Let A be the original 17-edge graph's adjacency matrix. Its automorphism group Γ acts on the heavy polytope P of normalized nonnegative vertex weights. A rule selects a vector h(w) satisfying 0 ≤ h(w) ≤ w and sum h(w) = 1/2. Require h(γw) = γh(w) for every γ in Γ, and allow discontinuous rules. For the least possible worst ordered-edge cost C of such a rule, the following bounds hold:

    (64 − √46)/900 ≤ C ≤ 635755/10000000.

They place C between 0.0635751889076386… and 0.0635755. The distance between the two exact bounds is below 0.000000312. In particular an equivariant rule can fail to achieve the unconstrained 1/25 even at a single symmetric weight. The statements apply to the fixed original graph and polytope. This certificate does not add an original full-dimensional simplex to the pointwise W160 ledger.

For each weight, a Γ-equivariant rule must choose a half fixed by its stabilizer. Conversely, choose the lexicographically least representative in each finite Γ-orbit of weights, select a stabilizer-fixed feasible half there, and transport by Γ. The stabilizer condition makes the result independent of the element used for transport. If a tie rule is desired, the lexicographically least energy minimizer exists in the compact stabilizer-fixed feasible set. Thus one can bound C separately for each possible stabilizer. The reader exhaustively reconstructs the four graph automorphisms.

## An exact quadratic-field lower bound

Write t = √46. The graph involution (0 1)(2 5)(3 4)(6 7)(8 9) has the five displayed pairs of vertices. Give the two vertices in each pair the same mass. In the displayed order their masses, before division by 60, are

    7−t, t−1, 19−t, t−1, 6.

The reader verifies normalization and every original heavy inequality in the real quadratic field. A half fixed by this involution has five orbit coordinates x, subject to the listed box bounds and sum x = 15 in these units. The original edge list supplies its exact quadratic cost xᵀQx. Its minimum is 256−4t. Two minimizing orbit vectors are

    (0,5−t/2,5−t/2,t−1,6) and (7−t,t−1,9,0,0).

After dividing by 60² the minimum is (64−t)/900. The proof checks all 243 specifications of a coordinate as zero, at capacity or free. In the relative interior of a face a minimizer satisfies Qx = λ1 on the free coordinates. Those linear equations and the mass equation have rational coefficient matrix and right side in Q(√46). For each nonsingular matrix the verifier solves them by exact cofactors, tests feasibility, and compares the energy to 256−4t. It finds 43 feasible critical points counted by face, with two attaining the bound. A singular stationary face adds no smaller candidate: a nonzero null direction z of the bordered matrix has sum z = 0 and Q_FF z proportional to 1. The first and second variations along z therefore vanish. Move to the boundary without changing the energy and repeat on a smaller face. The box is bounded, so each such step reaches a new active coordinate. All field comparisons are exact integer comparisons against 46 times a square.

## A half for every stabilizer

For a trivial stabilizer, the following argument works on every finite triangle-free graph. Let D be the largest weighted degree and take an independent neighborhood of mass D. If D ≥ 1/2, scaling the weights on that neighborhood gives a zero-cost half. For D < 1/2, keep the whole neighborhood and take a fraction u = (1/2−D)/(1−D) of all other weights. The total ordered edge mass is at most D. The edge mass from the neighborhood to its complement, counted in one orientation, is at most D². Hence the ordered cost is at most

    2u(1−u)D² + u²D = D(1/2−D) / [2(1−D)²] ≤ 1/16.

The last inequality follows from (1−3D)² ≥ 0.

For the whole group and each order-two subgroup, impose equal weights and equal half coordinates on its vertex orbits. The reader enumerates the vertices of each fixed polytope from the original halfspaces, recursively cones over facets, and checks all recorded midpoint subdivisions. At each simplex vertex the certificate gives exact feasible **invariant** halves. Interpolating one row gives an invariant feasible half on the entire simplex. Within a simplex, the weighted mean of its polarized endpoint costs obeys the stated limit for every pair of endpoints. Expanding the quadratic form in barycentric coordinates shows one of the rows attains that limit or less at every point. Numerical optimization proposed candidates; the verifier checks every accepted equality and inequality with integers.

| Stabilizer to be respected | Dimension | Checked cells | Policy rows | Polarized inequalities | Upper bound |
|---|---:|---:|---:|---:|---:|
| Whole group | 3 | 3 | 3 | 30 | 1/16 |
| (2 4)(3 5)(8 9) | 6 | 18 | 52 | 504 | 1/16 |
| (0 1)(2 3)(4 5)(6 7) | 5 | 17 | 62 | 357 | 1/16 |
| (0 1)(2 5)(3 4)(6 7)(8 9) | 4 | 62 | 147 | 930 | 635755/10000000 |

Run `node verify.mjs` to reproduce both bounds. The existing pointwise sparse-half result for graphs homomorphic to vertex-deleted Vega graphs was announced by Bispo, Mendonça, Mota and Parente at LAWCG 2024. This calculation concerns the extra requirement of graph-automorphism equivariance. [LAWCG annals, p. 42](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42)
