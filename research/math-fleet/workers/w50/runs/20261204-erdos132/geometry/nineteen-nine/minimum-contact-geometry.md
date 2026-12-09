# Positive weights for three minimum contacts

MinimumContactGeometry.lean supplies five geometric exports. Its input directions use the existing Plane, normSq, dot, and det definitions from ThreeContactGeometry.

Three equal-radius circle points whose pairwise squared chords exceed twice the squared radius have pairwise negative central dot products. For the first two vectors A and B with squared norm s, write q for A dot B, r for A dot C, and v for B dot C. The unnormalized weights are qv-sr, qr-sv, and s²-q².

The first two weights are positive directly from the negative dot products. The third is positive by the planar Gram identity. If it vanished, A and B would be opposite, which contradicts both having negative dot product with C. The two coordinate identities for the weighted sum follow by polynomial expansion. Dividing by the sum of the weights gives positive barycentric weights summing to one.

The arbitrary-center wrapper transports these weights by translation. The final three_minimum_mates_impossible theorem combines the centered circle weights with WeightedDiameterMates.weighted_three_mates_impossible at 7197e8da64f0fbe9bdc04f148773174fd4eff607. It accepts three planar contact points and three mates, their equal radii and diameter lengths, the short-radius and pairwise diameter bounds on mates, and the scalar diameter-height gap. It concludes the three-mate configuration is impossible.

The exact checker independently expands four polynomial identities over the integers, with zero residual terms in every identity. It also verifies the positive Gram weights and zero weighted coordinates for all twenty-four ordered surrounding triples in a twelve-direction rational circle fixture.

All five Lean statements are source complete, with no proof holes or additional axioms in the file. Native compilation and axiom auditing remain pending. The remaining finite-set and minimum-contact graph transports belong to the continuing proof assembly.
