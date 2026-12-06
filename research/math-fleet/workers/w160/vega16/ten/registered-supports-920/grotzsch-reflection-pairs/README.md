# Paired halves in the reflection-fixed Grötzsch weight polytope

Number the pentagon vertices 0–4 and their Mycielski shadows 5–9 in the same order. Vertex 10 is adjacent to all shadows. Let $Q(x)$ count both orders of each graph edge, with weight $x_u x_v$. Suppose $w$ is nonnegative, has total 1, assigns at most 2/5 to every independent set, and assigns at least 1/2 to the path $7,1,0,9$. Suppose further that $w$ is invariant under the reflection whose vertex orbits are `{0,1}, {2,4}, {3}, {7,9}, {5,6}, {8}, {10}`.

Then there is $0\le h\le w$ of total 1/2 such that $Q(h)+Q(w-h)\le 2/25$. The reflection exchanges the ends of the prescribed path. The 4D theorem in the adjacent `grotzsch-path-pairs` directory adds two independent linear equalities to these hypotheses.

## Proof

Express a weight by its seven orbit totals. Enumerating the 103 independent sets supplies 16 maximal ones. Nonnegativity, independence and the path constraint reduce to 18 distinct halfspaces in the normalized affine space of dimension six. The verifier solves all 18,564 intersections of six candidate boundary hyperplanes and recovers the 25 vertices. Every vertex of a bounded full-dimensional polytope has six linearly independent active normals in the normalized space. The verifier computes independent ranks and builds a recursive fan of 49 simplices by coning an apex to all facets that omit it. Every ray from this apex through the interior meets one such facet, so the simplices cover the polytope and their closed faces.

Each internal tree node cuts a simplex along the midpoint of one edge. Retaining that midpoint and alternately deleting its two endpoints covers the entire original simplex. On a leaf with corner weights $w_i$, the packet supplies feasible corner halves $h_i$. Write $B(x,y)=\sum_{uv\in E}(x_u y_v+x_v y_u)$. The verifier checks $B(h_i,h_j)+B(w_i-h_i,w_j-h_j)\le 2/25$ for every ordered pair of corners. For barycentric coefficients $a_i$, the interpolant $h=\sum_i a_i h_i$ is feasible at $w=\sum_i a_i w_i$. Summing the ordered inequalities with coefficients $a_i a_j$ gives the claimed estimate.

The bound is sharp on the uniform distribution on the induced pentagon $7,1,0,9,10$. It is reflection-invariant, has path mass 4/5 and independence maximum 2/5. On this pentagon one may minimize the paired objective over extreme feasible halves. Redistributing the weights of two unfilled coordinates with fixed total gives quadratic coefficient $-4A_{ij}\le0$, so an endpoint never increases the cost. The 30 extreme choices have minimum 2/25, as the independent pentagon calculation in the preceding proof shows.

Under any of the 104 original Grötzsch homomorphism restrictions with 76 source supports audited in the preceding directory, this applies to each source weight whose grouped pushforward is reflection-invariant after the prescribed dihedral relabelling. Proportional splitting on each nonempty fiber pulls the pair back without increasing its summed cost. The same endpoint rounding argument yields the extreme choice used in the registered complementary-pair condition. This result covers a continuous subfamily. It does not certify all capacities on any one of the 76 supports.

## Replay

Run `node verify.mjs` in this directory. It exhaustively checks the geometry, split trees, endpoint capacities and every polarized inequality with integer arithmetic. Run `node generate.mjs > rebuilt.json` to regenerate the certificate independently of the verifier. The original and regenerated files, each including its final newline, have SHA-256 `9179c8b8c966b4e25ae6573ef9dcaf44fb567c6e0021c907036b73a5adebdf7d`. The generator uses bounded combinatorial search to discover halves. Acceptance depends only on the independent arithmetic verifier. The attached report records 6,328 verified simplices, 44,296 endpoint feasibility checks and 310,072 ordered inequalities, with repeated weighted endpoint pairs cached across neighboring cells.

These are research-level exact finite certificates. This packet contains no native Lean verdict or new registered filing.
