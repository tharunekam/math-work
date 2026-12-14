# W160: blending feasible vertex halves before affine interpolation

2026-12-13. Scoped continuation of PR #813. The original Vega16 graph, capacities, optimum and complementary selectors, and all original attribution are unchanged. This is not a registered-cell proof.

## Mathematical argument

At vertex i, let u_i^0,u_i^1,u_i^2 be the three original feasible halves. For any nonnegative coefficients c_{ij} summing to one, h_i=sum_j c_{ij}u_i^j is a feasible half by coordinatewise bounds and linearity of mass. Interpolating h_i with physical barycentric coordinates gives a feasible half throughout the simplex. Its energy slack matrix has entries 1/25-B(h_i,h_k), so copositivity guarantees the full triangle. This is distinct from taking a weighted mixture of *energies*: the blended half is an actual new feasible vector and its energy includes the bilinear cross terms. No sign assumption on those cross terms is needed. Each vertex can choose a different blend. The exact test uses denominator six times the product of the original denominators, so all choices at a vertex share the same positive diagonal scaling. Copositivity is invariant under positive diagonal congruence. For three vertices use the exact signed Schur test of EXACT-TRIANGLES.md. Independent positive verification reconstructs the blended numerators directly and computes every entry from all original graph edges, then checks all nonsingular bordered stationary faces as in OPTIMAL-TRIANGLES.md.

## Exact executed sample

Inputs and original blob IDs are the same as SUBDIVIDED-TRIANGLES.md. The verifier checked 6812 feasible vertex alternatives, including pair midpoints, both trisections, and the centroid. Of 10,250 triangles, 9,379 individual, 5 complementary-paired, 61 weighted and 1 subdivided certificates were excluded; 804 remaining triangles searched, 1744680 new exact Schur tests, 0 additional certificates (0 already using midpoints). Every positive certificate passed the direct-edge bordered determinant check. Updated global lower bound 17142234 distinct catalogue triangles (not an exhaustive census). Failures exclude only this finite blend catalogue. No new registered whole-cell coverage (last verified 991/1006).

Verifier blob a192004286c528116687f7dd2c1164224fd24e41; result blob ee8815c271790a7abcf12aa5348d4a480a431866. Reproduce using Node with arguments ResidualPairs.lean ResidualSelectors.lean origins.json graph-audit.json weighted-mixtures.json subdivided-triangles.json. Compare output to blended-triangles.json. Executed in a JavaScript BigInt engine; independent owner review and hosted replay pending.

## Prior hosted verification

Run 49141094771, job 151165951680, completed successfully. Logs show the exact subdivision replay and cmp against the pinned result, including 14,357 recursive visits, and all 31 actual compiler axiom reports exclusively [propext, Classical.choice, Quot.sound]. This is internal support acceptance, not public credit or root acceptance.
