# Balanced cuts on scaled copies of the support faces

The Vega16 capacity polytope P has nonnegative weights of sum one and independent-set mass at most 2/5, together with its original project constraints. For each of the 5,794 strict support masks S in policies.json, let Pₛ be the face defined by setting all coordinates outside S to zero. Its center c is the normalized sum of the original primitive integer vertex representatives in that face.

At every weight (1 − t)c + tv with v in the indicated face, there is a balanced cut whose two sides have combined ordered energy strictly below 2/25.

| Faces | Scale t | Smallest certified margin below 2/25 |
| --- | --- | --- |
| All 5,794 support faces | 1/13 | 2501/36542025 |
| The 76 Grötzsch-only support faces | 2/13 | 600739/2875640625 |
| The full polytope | 3/25 | 2291147433/23103659468750 |

The conclusions hold at every smaller nonnegative scale because a segment from c to a point of its face lies in the face. The full-support assertion covers a 15-dimensional copy of P. The margins are lower bounds on what the constructed cut achieves.

## Proof

Write A for the symmetric adjacency matrix, B(x,y) = xᵀAy and Q(x) = B(x,x). Fix the certified half h at the center c. At every face vertex u choose a half gᵤ minimizing the mixed energy Mᵤ = B(h,gᵤ) + B(c−h,u−gᵤ). Only the term (A(2h−c))ᵀgᵤ depends on the choice. Fill the coordinates of u in order of increasing coefficient until the total is 1/2. Moving any available mass from a larger coefficient to a smaller one proves this attains the minimum. The verifier works with integer numerators and breaks ties by coordinate index.

For a convex combination v = Σ λᵤu, take g = Σ λᵤgᵤ. This gives a feasible half of v. Its mixed energy with the fixed center cut is exactly Σ λᵤMᵤ. Nonnegative adjacency gives Q(g) + Q(v−g) ≤ Q(v). Every vertex neighborhood is independent because the graph is triangle-free. Each coordinate of Av is consequently at most 2/5, so Q(v) ≤ 2/5.

The interpolated half (1−t)h + tg has combined ordered energy at most

$$
(1-t)^2\bigl(Q(h)+Q(c-h)\bigr)
+2t(1-t)\sum_u\lambda_u M_u+\tfrac25 t^2.
$$

It suffices to check this expression at each face vertex. The verifier checks all 1,664,964 center–vertex incidences. The three parameter ranges together require 1,740,763 strict integer comparisons. The endpoint rounding argument in README.md yields an admissible extreme half and its complement with at most this energy, excluding the strict paired-cut premise on each displayed region.

The source uses the original W160 capacity-polytope vertices and extends the segment interpolation described in capacity-polytope/DIRECTIONS.md. The separate center-policy replay, pins and original graph sources are documented in README.md. Run `node verify-interior-copies.mjs` in this directory and compare its output with interior-copies-receipt.json. The program checks the hashes of all ten original vertex shards, graph, support-pattern classification and center-policy table before computing the margins.
