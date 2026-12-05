# Removing a prescribed empty face by whole-direction moves in \(Q_4\)

A move replaces any subset of the eight edges parallel to one coordinate, leaving all other edges fixed. Both endpoints must be four-cycle-free. Call a graph covered if each coordinate square contains an edge. The following counts use the 456 **labeled** 21-edge graphs having a prescribed empty face, fixed as the square through vertex zero on axes 0 and 1. Of these graphs, 440 have one empty face and 16 have two.

| Highest covered edge count attainable in one move | Initial graphs |
|---:|---:|
| 21 | 136 |
| 22 | 312 |
| 23 | 8 |

Every initial graph can therefore remove all empty faces in one move without dropping below 21 edges. A strict increase can require a neutral first move. The next table gives the minimum number of moves to a covered graph with more than 21 edges, allowing only neutral moves before the last step.

| Minimum moves | Empty intermediate faces allowed | Every intermediate graph covered |
|---:|---:|---:|
| 1 | 320 | 320 |
| 2 | 136 | 120 |
| 3 | 0 | 16 |

For example, starting at 0x1fef74dc, the covered path 0x1fef74dc → 0x1fef69dc → 0x1fef697c → 0x1fefd67c has edge counts 21, 21, 21, 22. Its three changes affect axes 1, 0 and 1 respectively. All move witnesses are reversible as replacements of the indicated direction: both endpoint graphs satisfy the cube constraints. The edge count decreases on reversal of a strict improvement.

## Completeness and replay

Write the cube as \(Q_2\times Q_2\) with the distinguished horizontal layer empty. The four outer square fibers and the three other horizontal layers partition all remaining edge choices into seven edge-disjoint squares. Each can contribute at most three edges. At 21 edges each must omit exactly one of its four edges. The checker enumerates all \(4^7=16,384\) tuples of omissions and filters them against all 24 cube faces. This gives the complete initial family.

For each graph and each direction the checker enumerates all 256 replacement subsets, discarding graphs below 21 edges and graphs with a full square. Breadth-first search over neutral moves determines the shortest strict-improvement distances. For covered-intermediate searches, it discards every neutral neighbor with an empty face.

Edges are encoded with one bit per edge. Slot order is direction first, then increasing vertex \(v\) among those with \(v_i=0\). Bit zero is the least-significant bit. A horizontal four-cycle anywhere in \(Q_4\) is a coordinate face, so direct face masks test square-freeness.

The 16 automorphisms that translate along the distinguished face and permute its two axes and its two complementary axes partition the initial family into 33 orbits. The JSON receipt supplies a maximum one-move witness and both shortest strict-improvement paths for each orbit representative, with its multiplicity. The checker transports each witness through every listed automorphism, tests the forward and reverse move relation, and recomputes the numerical census directly on all 456 starts independently of the orbit reduction.

Run python3 -B q4_empty_direction_moves.py and compare its output byte-for-byte with q4_empty_direction_moves.json. The result concerns \(Q_4\) at a fixed edge count. It does not classify larger cubes.
