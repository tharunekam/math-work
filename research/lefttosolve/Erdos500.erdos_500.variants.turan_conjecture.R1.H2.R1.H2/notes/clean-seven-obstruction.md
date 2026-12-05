# A minimal forbidden clean link on seven vertices

The graph has a four-clique on vertices 0,1,2,3 and three independent outside vertices 4,5,6. Their neighborhoods in the clique are respectively {0}, {1} and {2,3}. It cannot be the link of a clean 3-uniform hypergraph. Every proper induced subgraph can be such a link.

The graph occurs on vertices 0,1,2,3,4,5,13 of the independently checked sixteen-vertex example that shatters four columns and avoids the three obstructions through order six. Its adjacency masks and the exact induced embedding are included in the packet.

## Negative certificate

For a putative clean extension, introduce a pivot and 35 Boolean variables for the triples on the seven link vertices. The pivot quartets fix 25 of these bits. The other ten are free. The 35 nonpivot quartets give 175 clauses excluding one-edge and four-edge patterns, for 200 clauses including the pivot units.

The stored refutation has one binary split, 42 unit inferences and two terminal conflicts. The verifier reconstructs every clause from the graph and checks each inference. It separately enumerates all 1,024 assignments of the ten free bits and checks all 70 four-sets of the eight-vertex host. None is clean.

## Minimality witnesses

Every single-vertex deletion has a complete seven-vertex clean host witness. The verifier checks every four-set of each witness and its exact pivot link, as well as its transport from the previously verified six-vertex census.

| Deleted vertex | Canonical six-vertex graph mask | Host hyperedges |
|---|---|---|
| 0 | 119 | 17 |
| 1 | 119 | 17 |
| 2 | 1191 | 18 |
| 3 | 1191 | 18 |
| 4 | 1471 | 20 |
| 5 | 1471 | 20 |
| 6 | 1215 | 20 |

The mask convention is bit b(b−1)/2+a for edge {a,b}, with a<b. Cleanliness is preserved by taking an induced subhypergraph. Consequently the single-vertex witnesses establish realizability for every proper induced subgraph.

## Replay

Run `node verification/verify-seven-obstruction.js verification/clean-seven-obstruction.json verification/clean-links-through-six.json`.

The verifier rejects a reversed refutation unit, an altered clause, an altered source embedding and a missing witness edge. This packet proves one obstruction of order seven and makes no classification claim at that order. Its Boolean certificate has not yet been translated into a Lean kernel proof.
