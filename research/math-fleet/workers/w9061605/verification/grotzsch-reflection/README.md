# Sparse halves for reflection-invariant Grötzsch weightings

Let the Grötzsch graph be the Mycielskian of the cycle on vertices 0 through 4. Vertices 5 through 9 are their respective shadows, and vertex 10 is the apex. Give its vertices nonnegative real weights of total one. Assume every independent set has mass at most 2/5 and that the weighting is invariant under any reflection of the pentagon, acting on shadows in the same way. Then there exists a vector `h` with `0 ≤ h ≤ w`, total mass 1/2, and ordered edge energy at most 1/25. This closes the full six-dimensional reflection domain, including its boundary.

The previous `grotzsch-reflection-pairs` result assumes in addition that the path 7–1–0–9 has mass at least 1/2, and bounds the sum of both complementary energies. Here only one sparse half is needed. For example, weights proportional to `(1,1,1,2,1,1,1,1,1,1,2)` are invariant under the reflection preserving vertex 3. Their largest independent mass is 5/13, and each of the five rotated paths has mass at most 5/13. The constant 1/25 is attained on the uniform original 5-cycle. A sparse half can be chosen at an extreme point by shifting mass between two nonsaturated coordinates: along that line its energy is affine or concave. An extreme half on the uniform cycle fills two vertices and takes half the weight of a third. If the full vertices are adjacent their edge contributes 2/25, and if they are nonadjacent the third touches at least one of them. The lower bound 1/25 is attained by filling 0 and 2 and taking half of 3.

## Certificate and proof

Represent the weighting by the total masses on `{0,1}`, `{2,4}`, `{3}`, `{7,9}`, `{5,6}`, `{8}` and `{10}`. The graph has 103 independent sets, 16 of them maximal. Nonnegativity and the distinct maximal independent-set inequalities define 17 homogeneous halfspaces in the normalized six-dimensional simplex. The verifier intersects each of the 12,376 choices of six bounding hyperplanes using exact cofactors. It recovers all 27 vertices: a vertex has six independent active constraints after normalization, since a nonzero null direction would give a nontrivial segment through it. At each positive-dimensional face, rays from a selected vertex enter a facet omitting that vertex. Recursive coning to these facets gives 64 simplices covering the domain.

Within each simplex, replacing either endpoint of an edge with its midpoint divides that simplex into two closed children. The certificate performs 114,901 splits and reaches 114,965 terminal simplices. At vertex `i` of a terminal simplex the packet supplies a feasible half `hᵢ`. For every ordered pair of corners it verifies `B(hᵢ,hⱼ) ≤ 1/25`, where `B` is the ordered bilinear edge form. Given barycentric coefficients `aᵢ`, the vector `h = Σ aᵢ hᵢ` is feasible at the weighted point, has mass 1/2, and has energy at most `(Σ aᵢ)²/25 = 1/25`. The verifier checks 804,755 endpoint assignments and 5,633,285 ordered pair occurrences, comprising 500,325 distinct weighted conditions. Rotations conjugate every pentagon reflection to the displayed one.

This result gives a sparse half on any supported Vega16 weighting for which a support homomorphism to this donor graph has reflection-invariant pushed weights satisfying the mass bound. The 16-vertex registered theorem includes further weights. The certificate has passed integer replay. Its Lean formalization is a separate ongoing stage.

The generator and independent verifier adapt the prior W160 reflection-path source at `5fea72e026cb2478884322aa310bc4f8d81a6fcd`. The audit constructs the graph and its halfspaces separately, checks the entire root fan and replays every midpoint and integer inequality. Run in this directory with Node.js and XZ Utilities.

```sh
xz -dc certificate.json.xz | node verify.mjs > replay.json
cmp replay.json receipt.json
node generate.mjs | sha256sum
```

The uncompressed JSON SHA-256 is `a1c5dfc5edcfff4fb06374338af3e2e3811b76e3a98a9fb7073be944fb3b9f0d`. The compressed SHA-256 is `77db2cb8a7cefc3c8d8723ddd2b080fe9970df92bd4e61da18d227e5c2dad748`.
