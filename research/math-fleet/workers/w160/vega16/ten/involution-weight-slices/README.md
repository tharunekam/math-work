# Sparse-half certificates for every weight with a nontrivial graph symmetry

For the original W160 graph with 17 edges, every heavy real weight fixed by a nonidentity graph automorphism admits a half of mass 1/2 with ordered-edge energy at most 1/25. The automorphism group has exactly three nonidentity elements. The weight (8,8,0,0,0,0,8,8,4,4)/40 belongs to all three fixed spaces and attains equality, as shown in the neighboring invariant-weight-slice proof.

| Involution | Dimension | Vertices | Initial simplices | Certified cells | Policy rows | Polarized inequalities |
|---|---:|---:|---:|---:|---:|---:|
| (2 4)(3 5)(8 9) | 6 | 18 | 18 | 64 | 632 | 1,792 |
| (0 1)(2 3)(4 5)(6 7) | 5 | 16 | 17 | 21 | 111 | 441 |
| (0 1)(2 5)(3 4)(6 7)(8 9) | 4 | 14 | 15 | 17 | 87 | 255 |

Bispo, Mendonça, Mota and Parente announced a sparse-half theorem for graphs homomorphic to vertex-deleted Vega graphs in the LAWCG 2024 annals (printed p. 42). The W160 representative admits explicit homomorphisms into each single-vertex deletion of the 16-vertex Vega graph. The files here supply finite, independently checkable certificates of the bound on the displayed sections. The ambient source triangulation and its count of completed nine-dimensional simplices are separate. [LAWCG annals](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42) · [Exact homomorphisms](https://github.com/tharunekam/math-work/blob/adcd9e87d76f287b093839658dd4398226f7122b/research/math-fleet/workers/w160/vega16/ten/literature/both-representatives.json)

## Finite reduction

Restrict the original heavy-polytope inequalities to the common weights on vertex orbits. The coordinate bounds and mass normalization yield a bounded polytope. With N orbit weights, N−1 independent active rows of the restricted homogeneous inequalities together with the mass equation determine every vertex. The reader checks all 12,376, 3,003 and 330 selections for the six-, five- and four-dimensional sections respectively using exact integer Bareiss determinants.

In every positive-dimensional face, the facets are the maximal proper intersections with the original supporting hyperplanes. From the least-index vertex v, cone over subdivisions of all facets omitting v. A ray from v through any relative-interior point ends on one of those facets, and the finite union of closed cones contains the boundary by closure. Applying the same argument recursively constructs the starting simplices. Subsequent edge-midpoint bisections produce the recorded certified cells.

Each policy specifies one extreme feasible half at each vertex of its cell. Barycentric interpolation gives feasible halves throughout the cell. The reader checks the positive integral weights and all polarized endpoint costs. Their weighted means are at most 1/25, so at least one interpolated half meets the bound at every point. In the integer normalization total capacity is 15,360, half mass is 7,680, and each edge contributes twice to the diagonal energy.

Run `node verify.mjs`. The reader reconstructs the graph automorphisms, extreme points, recursive face covering, midpoint cells and exact energy inequalities. It exits unsuccessfully if any input cell remains unresolved.
