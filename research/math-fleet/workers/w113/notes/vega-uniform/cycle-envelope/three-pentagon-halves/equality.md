# Equality in the sparse-half bound on the full three-pentagon family

Let w = uU + sum a_i P_i, where the coefficients are nonnegative with sum one, U is uniform on the thirteen original vertices, and at most three distinct P_i are uniform on induced pentagons. Combine repeated pentagons and discard zero coefficients. Let m(w) be the minimum unordered edge energy among all real halves of w.

Then m(w) = 1/50 exactly when u = 0 and the subgraph induced by the union of the positive-weight pentagons is a blow-up of the five-cycle. Equivalently, the vertices of this union have exactly five different open neighborhoods when restricted to the union. In every other case m(w) < 1/50. This equality characterization is for the specified family of weightings on the original graph.

## Positive uniform coefficient

Every tetrahedron in the existing 45,760-face cover uses at U a half whose numerator vector on denominator 26 has ordered integer adjacency product 24. The checker verifies this for every one of the 76 possible uniform vectors in the certificate. All sixteen mixed products in each tetrahedron are at most 1/25 in normalized ordered units. The coefficient of U remains u on both sides of every edge bisection. Keeping the exact uniform diagonal term in the bilinear expansion gives

    m(w) <= 1/50 - (19/8450) u².

Indeed the uniform unordered energy is 12/26² = 3/169, so the saving in its u² term is 1/50-3/169. Degenerate cases with zero cycle weights follow by choosing auxiliary pentagons with coefficient zero.

## Sharp supports

The five vertices of an induced pentagon have different open neighborhoods within that pentagon. If the whole union has five different restricted neighborhoods, these vertices therefore represent all five classes. The adjacency of any two vertices is determined by their classes, because both rows of the symmetric adjacency matrix agree with the respective representatives on the union. Each class is independent, and the complete bipartite adjacencies between classes form the same five-cycle as on the representatives. Every additional induced pentagon meets each class in a single vertex, since distinct vertices of an induced five-cycle have different neighborhoods within that cycle.

Thus at u=0 every class has capacity exactly 1/5 in w. Any half projects by summing its coordinates in the five classes, giving a half on a balanced five-cycle. Its mass and unordered energy are preserved because the cross-class blocks are complete or empty. The previously verified balanced-cycle inequality gives energy at least 1/50. Conversely any optimal five-cycle half lifts by taking the same fraction of available mass at every vertex in a class. This proves equality.

## Strict supports

At a balanced pentagon there are ten endpoint halves with scaled coordinates bounded by two, total five and ordered integer edge product four, all on common denominator ten. For each pair of distinct pentagons the verifier compares all 100 mixed products. Exactly 328 pairs have a five-cycle blow-up as union. Of the other 1,817 pairs, a choice of endpoint halves gives mixed integer product zero in 679 cases and one in 1,138 cases. If the smaller product is K, the interpolated half at coefficients a,b has unordered energy

    1/50 - (4-K) a b / 100.

For every triple whose union has more than five restricted neighborhoods, the certificate supplies one integer endpoint half at each of its three pentagons. All three pairwise mixed products K_ij are at most four and at least one lies strictly below four. The unordered energy of their affine mixture is exactly

    1/50 - sum_(i<j) (4-K_ij) a_i a_j / 100.

Every coefficient in the active triple is positive, hence this half gives a strict improvement. There are 45,140 such triples, and 620 sharp triples. Of the sharp triples, 316 have support of size seven and 304 have support of size eight. Among sharp pairs, 148 have support of size six, 148 have size seven, and 32 have size eight. For a single active pentagon the balanced-cycle theorem applies directly.

## Reproduction

Run `node verify_tetrahedra.mjs C00PrimitiveGuard.lean` for the uniform-interior controls and `node classify_boundaries.mjs C00PrimitiveGuard.lean` for the complete boundary certificate. Both use the same pinned original graph source. The latter recomputes the 66 cycles, identifies their 10 optimal endpoint policies, verifies every sharp-support quotient entry against the original adjacency graph, reconstructs a strict selector for every other face, and compares the entire output byte for byte to the stored certificate. Each nonnegative pair or triple code stores the local option indices in base ten. The sentinel -1 refers to the verified quotient on that support. The direct geometric proof and finite certificate are complete; a native equality-classification theorem is a separate formalization.
