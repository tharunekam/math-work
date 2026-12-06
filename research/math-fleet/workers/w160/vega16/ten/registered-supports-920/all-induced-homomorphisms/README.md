# Induced Vega16 supports that map to the ten-vertex graph

Let V be the fixed 16-vertex Vega graph in the W160 packet, with vertices numbered 0 through 15. Let T be its 17-edge ten-vertex target, keyed 735071281600. An induced subgraph V[S] has a graph homomorphism to T if and only if it contains none of the ten unlabelled 11-vertex induced graphs represented by the masks in receipt.json. Bit i includes vertex i. This characterization is over induced subgraphs of this particular V.

Of 65,536 subsets S, 64,725 admit a homomorphism and 811 do not. There are 119 inclusion-maximal positive masks, with 16 of size 12, 84 of size 13 and 19 of size 14. All 118 inclusion-minimal negative masks have size 11, so every support of size at most ten admits a homomorphism. The partition of the 118 labelled masks into the ten abstract graphs has class sizes 6, 6, 36, 10, 4, 12, 6, 22, 2 and 14.

The four positive crown-pair conditions and nonempty core used by the original W160 owner leave 25,500 masks. Exactly 24,733 map to T and 767 do not. Earlier W160 Wagner and nine-vertex tables already handle 22,920 and 893 additional coarse masks respectively. The original ten-vertex map table contributes 920 after those two. This census establishes that searching for more unrestricted homomorphisms into the same target cannot yield an additional support in these 767. A support without such a map may still admit a sparse half by other arguments. The independent heavy-weight feasibility check is a separate condition. This finite classification does not increase the native Lean declaration count.

## Two ordinary forbidden subgraphs

There is a smaller characterization using ordinary subgraphs, in which an embedding preserves edges and may add edges. Write T for the fixed ten-vertex target above. For every induced support H of Vega16,

> H admits a homomorphism to T if and only if H contains neither the Grötzsch graph nor the following 11-vertex graph F as a subgraph.

F has vertices numbered 0 through 10 and edges

```
03 04 07 14 15 26 27 35 36 39 46 49 68 (7,10) (8,10) (9,10)
```

The Grötzsch graph is the Mycielskian of a 5-cycle. Its five original vertices are 0 through 4, its shadow vertices are 5 through 9, and its apex is 10. The two obstructions are edge-minimal for mapping to T. The certificate gives a T-coloring after each of their 16 and 20 respective single-edge deletions. F is 3-colorable. For the Grötzsch graph, any proper three-coloring could assign the apex color 3. Replacing each color-3 original by its shadow's color would properly color the original 5-cycle with only two colors, an impossibility. Coloring each original and its shadow alike from a 3-coloring of the cycle and giving the apex a fourth color shows its chromatic number is four.

Run `node two-patterns.mjs` for the short proof. It directly enumerates possible T-colorings of the two small fixed patterns, verifies all 36 edge-deletion maps, and independently tests both patterns for subgraph embeddings in every minimal negative 11-vertex support. The 16-edge pattern occurs in 96 of these supports, the Grötzsch graph in the other 22. The 119 positive maximum maps and these embeddings settle every support by restriction. Conversely, any occurrence of an obstruction uses exactly eleven vertices. Its induced 11-vertex support cannot map to T, whereas all its proper induced subgraphs can, so that support must be on the complete minimal-negative list. This also verifies the exact frequency of both types.

| Patterns present | All 65,536 supports | 25,500 coarse supports |
| --- | ---: | ---: |
| Neither | 64,725 | 24,733 |
| F only | 598 | 554 |
| Grötzsch only | 76 | 76 |
| Both | 137 | 137 |

Both ordinary patterns are needed, as the two middle rows show. The finite theorem classifies homomorphisms among the induced subgraphs of Vega16. Sparse-half witnesses on a graph containing one of the patterns can still be obtained independently.

## Verification

Run `node verify.mjs` from this directory with Node. It verifies each of the 3,191 induced edge images on the 119 maximal maps directly. For a negative mask, the independent Boolean variable-elimination checker starts with the adjacency relation on each edge. On removing a vertex x, it joins all factors mentioning x, then existentially quantifies its ten possible colors. Variables in all other factors are unaffected. By induction the remaining factors have a common satisfying assignment exactly when the original problem does. An empty factor certifies impossibility. The 118 runs construct 36,922,460 Boolean table rows, with at most six boundary variables. A final loop through all 65,536 supports checks exactly one of two alternatives: containment in a positive maximal mask or containment of a negative minimal mask. Restriction of a homomorphism proves both implications. The isomorphism search partitions the 118 minimal masks by exhaustive extension of isomorphisms and verifies adjacency and nonadjacency for each returned permutation.

Run `node generate.mjs HISTORICAL_CHECKOUT` to reproduce the finite certificate from the four hash-pinned original W160 data files. The generator uses a forward-checking backtracker and monotone mask inheritance, independent of Boolean elimination. The original owner previously supplied the source graph, target and coarse 59-map search at `960e5345d8fdb1bd7d7ca50cd8c80d73c1876caa`; its complete all-colors search already proves the earlier 767 coarse no-map results. This extension gives the full unrestricted support classification, explicit maximal positive and minimal negative antichains and the ten forbidden induced types. No registered submission is associated with this checkpoint.
