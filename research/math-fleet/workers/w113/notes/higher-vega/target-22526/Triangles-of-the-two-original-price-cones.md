# Sparse halves on all 620,805,091 price-generator triangles

Let the original twelve sites of Vega16 be 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14. On either of the two outstanding price cones (owner 668, flag 2 or 34), take an arbitrary convex combination of any three normalized original generators of that cone. The resulting real weighting admits a half of unordered edge energy at most 1/50. The weights of the convex combination may be arbitrary nonnegative real numbers summing to one. Repeated generators and endpoints are included.

| Original flag | Generators | Triangles certified from the common list of half selectors | Additional single affine selectors | Single edge subdivision | Total triangles |
|---|---:|---:|---:|---:|---:|
| 2 | 1,087 | 213,411,585 | 46,954 | 11,956 | 213,470,495 |
| 34 | 1,348 | 407,278,525 | 49,328 | 6,743 | 407,334,596 |

The last two columns use explicit original half selectors at all their rational corners. The single cut is the midpoint of an original generator edge except on seven triangles, which use other exact positive rational edge ratios. The third vertex is retained in each of the two subtriangles. A selector can vary from triangle to triangle, and the two half selectors on a common subtriangle boundary may differ. Either one supplies a feasible half there.

## Exact certificate

An integer capacity vector v of mass S represents v/S. The stored full-site mask and pivot specify an integer vector y with 0 ≤ y ≤ 2v and sum y = S. The physical selector is y/(2S). A convex combination of these selectors fits the corresponding combination of capacities and still has mass 1/2. Let A be the original symmetric adjacency matrix and set Qij = 4 Si Sj − 25 yiᵀ A yj. Nonnegativity of the quadratic form Q on the nonnegative orthant implies the claimed bound by substituting the convex coefficient at site i divided by Si. This scaling is positive.

The verifier checks the three diagonals and all binary inequalities for negative off-diagonal entries. If two off-diagonals are negative, order the indices so they meet at a pivot with positive diagonal u. In the notation l and m for those two entries and n for the opposite entry, completing the square leaves the binary form with diagonal uv−l², uw−m² and mixed entry un−lm. If that mixed entry is negative, the remaining test is det(Q) ≥ 0 because the determinant of the binary block equals u det(Q). The calculation uses signed integer arithmetic throughout. Every corner of a single-cut subtriangle contains at most one nonoriginal generator. The verified input bounds give S≤1,000 on original sites and S<1,000,000 at inserted points. Hence every cubic determinant term is bounded by 29³ times (1,000² × 1,000,000)², well below the signed 128-bit limit.

The common list stores 64 explicit physical selectors per ray. Distinct rays may take different selectors. The verifier checks all unordered triples, first using sign masks, then the determinant and, when needed, the independent choice at a third ray. Each exception record is keyed by the exact sorted generator triple and contains either three concrete physical selector codes or a subdivision ratio and six codes. The independent replayer reconstructs every original row from the two pinned proof sources, both box endpoints from actual capacities, and all required matrix entries from the literal original 12-site adjacency. No optimization solver is needed.

Run `python replay_price_triangles.py` alongside the original `sharp-joins-2.json`, `sharp-joins-34.json` and earlier numerical verifier modules. The recorded totals include every three-element subset of each original number of generators. This certifies their full two-dimensional skeleton. Higher-dimensional interiors require additional certificates. The independently registered all-segment theorem also characterizes the equality points on every original price-generator segment.
