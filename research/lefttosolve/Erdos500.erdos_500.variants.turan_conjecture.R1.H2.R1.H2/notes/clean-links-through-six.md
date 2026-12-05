# Clean links on at most six vertices

A 3-uniform hypergraph is clean when every four-set spans zero, two or three triples. The link of a vertex has an edge precisely when the pair together with that vertex is a hyperedge. Through link order six, the induced-minimal obstructions are the disjoint union of two edges, the six-vertex split graph, and the wheel consisting of a five-cycle with a universal hub.

The split graph has a four-clique and two nonadjacent vertices whose neighborhoods in the clique are complementary pairs. The wheel is an additional obstruction to the two patterns used in the earlier clean-link argument.

## Complete finite census

The enumeration covers every labeled simple loopless graph on at most six vertices. Every accepted isomorphism class has an explicit clean host witness. Every rejected class has an explicit embedding of one of the three obstructions, each accompanied by a replayable Boolean refutation.

| Link order | Graph classes | Realizable classes | Realizable labeled links | Clean labeled hosts with fixed pivot |
|---|---|---|---|---|
| 0 | 1 | 1 | 1 | 1 |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 2 |
| 3 | 4 | 4 | 8 | 11 |
| 4 | 11 | 10 | 61 | 173 |
| 5 | 34 | 28 | 834 | 5,784 |
| 6 | 156 | 98 | 19,096 | 267,167 |

The host has one more vertex than its link. The labeled host counts at orders six and seven agree with the earlier independent induced-four-set enumeration.

For a fixed link, let k be the number of its edges on three chosen vertices. Cleanliness of those vertices together with the pivot fixes the remaining triple to zero when k is zero or three and to one when k is one. When k is two, both values are possible. The generator exhausts the remaining free bits and checks every nonpivot four-set. Across all 209 graph classes this requires 501,024 assignments. A separate unit-propagation search produced the same completion count for every class.

Permutation orbits are explicitly checked to be disjoint and to cover every labeled graph. The three minimal refutations are replayed by a verifier that checks each unit inference, both branches of every split, and each final contradicted clause. Removing an edge from a stored positive witness and reversing a unit literal in each of the three negative certificates are rejected by the independent checks.

## The wheel contradiction

Label the pivot 0, the rim in cyclic order 1,2,3,4,5 and the hub 6. Write abc for the zero-one indicator of a triple. Pivot quartets force

`126=236=346=456=156=0` and `124=134=135=235=245=1`.

Put `x=(136,246,356,146,256)`. The hub quartets force `(123,234,345,145,125)=x`. The five four-rim quartets give

`x1+x2≤1, x2+x3≤1, x3+x4≤1, x4+x5≤1, x5+x1≤1`.

The hub quartets whose three rim vertices induce one edge give

`x2+x4≥1, x1+x4≥1, x1+x3≥1, x3+x5≥1, x2+x5≥1`.

Every coordinate occurs twice in each list. Their sums force twice an integer to equal five. The candidate theorem `W390Wheel.impossible` expresses this argument using the existing `W390SplitLink.Faces` and `LocallyClean` definitions. Its Lean compilation remains to be checked.

## Replay

Run `node verify-clean-links.js --check clean-links-through-six.json` to reproduce the complete census, all witnesses and all three refutations byte-for-byte. Run with `--write` to regenerate the JSON.

The sufficiency statement applies to link order at most six. Each obstruction is forbidden at every order because restricting a clean host to the pivot and an induced set preserves cleanliness.
