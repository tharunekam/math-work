# Homomorphisms of induced Vega16 subgraphs to three fixed targets

Let G be the eleven-vertex Grötzsch graph, T the ten-vertex target used in the W160 proof, and F the sixteen-edge obstruction specified in README.md. For an induced subgraph H of the fixed Vega16 graph, the exact characterizations are as follows. Containment in this table means ordinary subgraph containment.

| Target admitting a homomorphism from H | Necessary and sufficient condition | Supports |
| --- | --- | ---: |
| The triangle | H omits G | 65,323 |
| G | H omits F | 64,801 |
| T | H omits both F and G | 64,725 |

The embedding of T into G sends the original ten W160 labels to 7, 9, 5, 6, 2, 4, 0, 1, 3, 10. It identifies T with the induced graph after deletion of shadow 8. There is also an explicit proper three-coloring of T. The 119 maps in certificate.json therefore cover the 64,725 common positive cases for all three targets. For the 598 remaining supports with F alone, 13 maximal support maps supply proper three-colorings. For the 76 with G alone, 14 maximal support maps prove homomorphisms to G. All 213 containing G have chromatic number four, since the entire source graph is explicitly four-colored. An independent exhaustive eleven-vertex search shows F admits no homomorphism to G. Composition with subgraph inclusions proves each negative implication.

Each of the 76 G-only masks contains a copy of G and admits a map to G. A proper subgraph of G has a map to T by the 20 edge-deletion certificates and is therefore three-colorable. Every endomorphism of G must be surjective on vertices and thus an automorphism. Composing its inverse with the map on a copy yields a retraction. The 76 masks comprise 22 supports with eleven vertices, 40 with twelve and 14 with thirteen. This identifies a single potential donor for the 76 sparse-half conclusions. The present calculation proves their homomorphism and retraction properties. It makes no new assertion about sparse halves on real weights on G.

This simultaneous characterization uses the actual induced supports of Vega16. The twelve vertices 1, 3, 8, 11, 13, 15, 21, 26, 27, 28, 29, 31 in the categorical product of the triangle and G provide an explicit counterexample to extending it to arbitrary graphs. Here vertex 11i+j represents the pair (i,j). Their induced subgraph has 22 edges and maps to both factors by projection. Consequently it contains neither the 4-chromatic G nor F, since F cannot map to G. Its exhaustive ten-color constraint problem has no solution in 1,865 backtracking nodes. Thus the two projections do not yield a T-map in general.

Run `node two-patterns.mjs` followed by `node three-targets.mjs`. The former verifies all base obstructions and positive support maps. The latter verifies the three individual target classes, the dual positive maps, and the product counterexample, using only the exact integers in the adjacent certificates. The prior W160 and 2024 sparse-half work are discussed in README.md and the parent directory. The third characterization identifies the original graph T without changing the native proof status.
