# The automorphism-invariant weight slice of the 17-edge graph

Let A be the adjacency matrix of the W160 graph with key 735071281600. In its heavy polytope P, weights sum to one and satisfy the inequalities in the original polytope.json. Write H(w) for the feasible halves 0 ≤ h ≤ w with coordinate sum 1/2. On the full fixed set F of the graph automorphism group,

    max over w in P ∩ F of min over h in H(w) of hᵀ A h = 1/25.

Both orientations of an edge contribute to the energy. The original graph and all inequalities are bound in the reader by SHA-256. This calculation concerns a three-dimensional set of real weights. It contributes no complete simplex to the nine-dimensional coverage count.

Bispo, Mendonça, Mota and Parente announced the sparse-half bound for graphs homomorphic to vertex-deleted Vega graphs in the LAWCG 2024 annals, printed page 42. The W160 representative maps to all sixteen deletions of the 16-vertex Vega graph. The present argument supplies an independent finite certificate and an explicit optimizing weight on the section. [LAWCG annals](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42) · [Exact maps](https://github.com/tharunekam/math-work/blob/adcd9e87d76f287b093839658dd4398226f7122b/research/math-fleet/workers/w160/vega16/ten/literature/both-representatives.json)

## Geometry

Backtracking over adjacency-preserving vertex permutations yields four automorphisms. Their orbits in vertex order are {0,1}, {2,3,4,5}, {6,7}, {8,9}. Set their common weights equal to a,b,c,d respectively. The mass equation is 2a+4b+2c+2d=1. The heavy inequalities give nine distinct homogeneous halfspaces. The section is bounded by its nonnegative coordinates and mass. A vertex must meet three inequalities whose restrictions to this affine hyperplane are independent. The reader solves all 84 triples by cofactors, checks every halfspace, and obtains the following six vertices in units of 1/40.

| Index | a | b | c | d |
|---:|---:|---:|---:|---:|
| 0 | 8 | 0 | 8 | 4 |
| 1 | 4 | 4 | 0 | 8 |
| 2 | 0 | 6 | 4 | 4 |
| 3 | 2 | 6 | 2 | 4 |
| 4 | 0 | 4 | 8 | 4 |
| 5 | 0 | 5 | 4 | 6 |

Two facets omit vertex 0, the triangle 245 and the quadrilateral 1235. The reader checks all halfspaces for their equality sets. Vertices 3 and 5 lie on opposite sides of the plane 012, splitting the quadrilateral into triangles 123 and 125. The cones from 0 over 245, 123 and 125 cover the polytope. Indeed, the ray from 0 through any interior point ends on a facet omitting 0, and compactness extends the covering to the boundary. The three tetrahedra have signed determinants −32, 48 and −48 in the indicated projection. Splitting tetrahedron 0125 at the midpoint of edge 02 leaves four regions to certify.

## Halves for the upper bound

On a tetrahedron each policy supplies four feasible endpoint halves. Interpolation with barycentric coordinates gives a feasible half at every point. The certificate supplies positive integer weights on a finite set of policies. For each of the ten pairs of endpoints the verifier bounds their weighted mean polarized cost by 1/25. Expanding the quadratic along the barycentric coordinates gives the same bound on the expected interpolated energy. At least one policy then supplies a half with energy at most 1/25. Over all four regions the reader tests 14 policy rows and 40 polarized inequalities. It also checks the selected endpoints, including the pivot value, with integral weights in units of 1/80.

## Sharpness

At vertex 0 one may minimize over halves having at most one coordinate strictly between its bounds. When two coordinates are interior, move mass from one to the other until a coordinate reaches a bound. With both orientations counted the quadratic coefficient along this segment is −2Aᵢⱼ ≤ 0, so an endpoint has energy no larger. Repeating reaches an extreme half. The verifier enumerates all 36 distinct extreme halves of vertex 0 and finds their minimum scaled cost is 256/6400 = 1/25.

Run `node verify.mjs` in this directory to reproduce the independent integer calculation. This research certificate has an executable JavaScript verifier.
