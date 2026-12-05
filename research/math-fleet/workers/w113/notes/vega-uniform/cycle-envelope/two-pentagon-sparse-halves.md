# A sparse half throughout every face joining two induced pentagons and the uniform weighting

Let U be the uniform weighting on the original 13-vertex Vega graph. For each induced pentagon C let v_C assign 1/5 to each of its five vertices. For all nonnegative u,a,b with u+a+b=1 and every pair of induced pentagons C,D, the weighting w=uU+a v_C+b v_D has a half whose unordered edge weight is at most 1/50.

## Construction and proof

The table covers all 2,145 unordered distinct pairs of the 66 original pentagons. For 2,143 pairs the triangle with corners U,v_C,v_D uses a single affine selector. For pairs (118,1936) and (790,1264), cut the edge between the two pentagons at M=(v_C+v_D)/2. The triangles U,v_C,M and U,M,v_D have separate selectors. If a≥b use weights (u,a-b,2b) in the first triangle. If a≤b use (u,2a,b-a) in the second. A coincident pentagon or a single pentagon ray is an edge of an already covered face.

Each triangle records three concrete corner halves h_i. All their coordinates are nonnegative and bounded by the corresponding capacity w_i, and each has mass 1/2. For barycentric coefficients lambda_i, s=sum_i lambda_i h_i is therefore a half of the required w. Write A for the original 0/1 adjacency matrix with both orientations. Every ordered corner product satisfies h_i^T A h_j ≤ 1/25. Consequently

    s^T A s = sum_{i,j} lambda_i lambda_j h_i^T A h_j ≤ (sum_i lambda_i)^2 / 25 = 1/25.

The unordered edge weight is one half of this value. This bound is sharp on the full family since it contains a uniformly weighted five-cycle. A balanced five-cycle of total mass one has minimum unordered half-cost 1/50. Its lower bound follows from the endpoint reduction on the cycle or the native balanced-cycle lemma at 81acad0ae47251352cda6b31c22ed7e2f8d4f6a3; a half of weights 1/5,1/5,1/10 attains it when the two full vertices are nonadjacent and the half vertex sees exactly one.

## Exact finite witness

The 2,147 triangles use 217 distinct integer vectors. Uniform-corner vectors have denominator 26, pentagon-corner vectors 10, and midpoint vectors 20. The table indexes all three vectors for every triangle and all triangles for every ordered-increasing pair of original masks. The verifier reads the SHA-256-bound original neighbor table, checks its symmetry and all 28 undirected edges, re-enumerates all 8,192 vertex masks, and verifies the 66 pentagons. For each corner it checks all capacity inequalities and the exact half mass. For each ordered pair of corners it checks the integer inequality 25 times the unscaled adjacency product ≤ the product of their two denominators.

Run `node verify_face_halves.mjs` beside `face-half-selectors.json`. The full replay covers 83,733 coordinate bounds, 6,441 half-mass equalities, and 19,323 ordered corner products. The explicit selectors and real interpolation argument establish the mathematical result. A Lean kernel receipt for this complete two-dimensional sparse-half construction is pending.
