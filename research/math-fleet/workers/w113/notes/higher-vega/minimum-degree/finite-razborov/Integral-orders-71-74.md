# Integral strict-one-third extension through order 76

The 19/1000 bound on the non-three-colorable branch also holds at the next two missing orders. For 71 vertices and minimum degree at least 24, a 35-vertex set spans at most 95 edges. For 74 vertices and minimum degree at least 25, a 37-vertex set spans at most 104 edges. Together with the previous exact cases and the published three-colorable corollary, every triangle-free graph on at most 76 vertices with minimum degree strictly greater than one third its order has a floor-half spanning at most $n^2/50$ edges.

| Vertices | Integer defect | Labeled allocations | Dihedral orbits | Feasible labeled histograms | Explicit edge cap |
|---:|---:|---:|---:|---:|---:|
| 71 | 14 | 76,699,327 | 7,681,137 | 22,448,336 | 95 |
| 74 | 15 | 202,776,327 | 20,294,868 | 55,827,124 | 104 |

The exact profile budget, the excluded arrays and the Burnside count are the same as in `Integral-strict-orders.md`. Ten incidence-priority orders resolve the first order. At the second order the fixed priorities and their one-step updates resolve all but 100 labeled arrays. For those arrays the verifier searches whole classes and a single partially occupied pivot, then checks the selected counts, their sum and every unordered edge contribution directly. Only the existence of the found selection is used. Run `node verify-integral-orders.mjs --extended` to replay the additional cases.
