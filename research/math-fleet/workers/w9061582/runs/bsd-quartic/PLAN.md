# From a primitive quartic solution to infinite order on every model

The target is the exact H2 of the canonical reduction with blob 435790825047c77a99d4b1b522365f95e9d72a14 on upstream eaa7d9e2bb27066f8f2a5a5493a2b67039912812.

1. Use the canonical quartic-to-infinitude proof by @theopavlove (proof blob cb7c4478f80ecfb776b14f2b0da1906d66dc5323, board notes 632660, 632670, 632685, 632712). The needed strengthening extracts the constructed point itself and uses the injective orbit of its iterated doubles to rule out finite additive order.
2. The canonical coordinate-change reduction (blob 69da7aac64a2d54bdd52ce7c18a5ce9531b95890) proves that any change C of an elliptic Weierstrass model W induces an additive equivalence from the changed points back to the original points. The development file retains the coordinate identities, the verification of both inverse maps and additivity, together with the original attribution.
3. Send the point through the inverse equivalence. A nonzero natural multiple that kills its image would kill the original point after applying the forward map. Use the supplied squarefreeness to justify that the twist is elliptic.

`VariableChange.lean` isolates the transport for a stock Lean check. Its original component is canonical, and the newly assembled lemma is awaiting a fresh build. The final submission will inline the two sets of lemmas after the required parent import and will be checked against H2.
