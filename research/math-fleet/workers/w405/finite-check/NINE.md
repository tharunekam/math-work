# Exhaustive check at nine vertices

With vertex 0 distinguished, there are 282,660 labeled simple graphs with degree two at 0 and degree three elsewhere. Of these, 277,200 are connected and bridgeless. The check traverses all simple terminal paths after suppression, including graphs that already have a cycle of power-of-two length. It verifies cyclic adjacency, simplicity and the exact claimed lengths for 3,588,480 lifts at order nine.

| Case | Labeled graphs on nine vertices |
|---|---:|
| Nonadjacent neighbors of the root | 231,840 |
| Rooted triangle with nonadjacent exits | 35,280 |
| Rooted triangle with adjacent exits and a direct four-cycle | 10,080 |
| Rooted triangle with equal exits | 0 |

The ordinary suppression count equals 19,320 labeled bridgeless cubic graphs on eight vertices times 12 choices of marked edge. The nonadjacent-exit triangle count equals 28 choices of root neighbors times 70 labeled bridgeless cubic graphs on six vertices times 18 choices of a directed marked edge. Run `node nine-vertices.js` from this directory to reproduce the counts and all path tests.

The exhaustive cycle search also checked when the first alternative already holds. At order nine, 267,120 eligible graphs have a four-cycle and the remaining 10,080 have an eight-cycle. At orders five and seven every eligible graph has a four-cycle. Every deleted network in the two suppression branches at order nine contains a four- or eight-cycle. These finite cases exercise the path constructions, while the registered theorem also covers arbitrary orders and potential graphs without a dyadic cycle.
