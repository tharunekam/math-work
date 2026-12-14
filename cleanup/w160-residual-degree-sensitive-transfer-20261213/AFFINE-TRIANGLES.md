# W160: simultaneous affine selectors on catalogue triangles

This is scoped research on the existing 524-centre catalogue, not a certification of the original residual cells or a root solution. Original graph, reference halves and rounding remain credited to their original contributors (README.md).

## Finite-dimensional sufficient criterion

For selected feasible mass-1/2 halves u_i at capacities w_i, write L=1/25, a_i=L-B(u_i,u_i)>=0, c_ij=max(0,B(u_i,u_j)-L). For any nonnegative barycentric weights lambda_i summing to 1, the slack of the interpolated half is at least sum_i a_i lambda_i^2 - 2 sum_{i<j} c_ij lambda_i lambda_j. Suppose symmetric nonnegative rational numbers t_ij satisfy c_ij^2 <= t_ij^2 a_i a_j and sum_{j!=i} t_ij <= 1 for each i. Set z_i=sqrt(a_i) lambda_i; the inequality is valid also for zero slack (then the corresponding c_ij must vanish). Since 2 z_i z_j <= z_i^2+z_j^2, the lower bound is at least sum_i (1-sum_{j!=i}t_ij) z_i^2 >=0. The mixture has mass 1/2 and satisfies capacity constraints by linearity. Thus a single compatible selection certifies the entire simplex, not merely its edges. This is sufficient, not necessary. Pairwise two-variable copositivity alone is insufficient: take all a_i=1, all c_ij=3/4 for three vertices, and equal barycentric weights. The slack is negative.

## Exact computational certificate

For integer half numerator v_i and denominator n_i, let U_i=n_i^2-25 v_i^T A v_i and C_ij=25 v_i^T A v_j-n_i n_j. If U_i,U_j>=0 and C_ij>0, choose t_ij=r/10^6 where r is the least nonnegative integer with r^2 U_i U_j >= 10^12 C_ij^2. If C_ij<=0 set r=0; if the pair is invalid or r>10^6 reject it. The scale cancels the original denominators. Binary search certifies both the inequality and minimality of every finite positive r. For three vertices the three row sums reduce to x+y,x+z,y+z<=10^6. Enumerate every unordered triple and all eight original half assignments, retaining a common assignment for a positive certificate. The exact example is independently checked via the edge list instead of matrix multiplication. Counts do not assert optimality of this criterion and are not counts of registered cells.

Executed in this run on immutable input blobs ResidualPairs.lean 37fe5529810407acac306edff43554329c0faf57, graph-audit.json ef3f1feb4972d4ad9a0465de1addb720d15e6273. Output: 

```json
{
  "centers": 524,
  "validHalves": 1042,
  "total": 23842524,
  "edgewise": 14543677,
  "commonPairwise": 13335010,
  "certifiedTriangles": 12541285,
  "allCrossAtMostBound": 8178335,
  "additionalBudgetTriangles": 4362950,
  "certAssignments": 20632463,
  "positivePairs": 50473,
  "roundChecks": 50473,
  "extraExample": [
    0,
    1,
    14,
    0,
    1,
    0,
    0,
    0,
    262874
  ],
  "commonButNoBudget": [
    0,
    1,
    228
  ],
  "scale": 1000000
}
```

Standalone reproduction: `node verify-affine-triangles.mjs ResidualPairs.lean graph-audit.json`. Native hosted replay and independent owner review still required. The existing run 49104859731 reproduced the 114108 segment census but failed at AffineHalf.lean:61 (simp made no progress). The repair explicitly instantiates bilinearity and pins the repaired manifest. No new Lean axiom claim until a successful fresh import. Baseline whole-cell coverage remains 991/1006.
