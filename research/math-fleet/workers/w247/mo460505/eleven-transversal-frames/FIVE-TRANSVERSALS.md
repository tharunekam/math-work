# At most four fully transversal C11 block orbits

No Steiner 2-(66,6,1) direction design with an automorphism of order eleven has five block orbits in which each block meets all six point orbits. For this assertion the positions of the five transversals are arbitrary. The two checks do not assume proportional columns or an additional automorphism.

## A unique multiplicity matrix

The eleven-action is semiregular on points and blocks. Use one representative of each of the thirteen block orbits. For each eleven-point layer its thirteen multiplicities sum to 13, and the sum of their unordered internal pair counts is five. They are at most three. This gives two profiles: five doubles, three singles and five zeros, or one triple, two doubles, six singles and four zeros. If five wholly transversal block orbits are present the second profile is forced in every layer.

Remove any five of the transversals. In the remaining eight columns each layer has row profile 00001223. Two distinct layers have remaining row scalar product 11−5=6, since their eleven cross-layer difference classes are covered once. Each block column still sums to six. The check constructs the layer rows in succession. It sorts within every set of columns indistinguishable by earlier rows, and computes the last layer by subtracting from the column sums. It finds 120 intermediate ordered-layer matrices. Taking all 720 layer permutations and sorting columns leaves exactly one matrix.

Write the resulting eight block columns as six-digit layer strings:
`000123, 002220, 013002, 031200, 120030, 200301, 220002, 302010`.
Here the ordering of layers is 0,1,2,3,4,5. For six layer pairs the whole residual contribution of six differences comes from a single 3-by-2 block. Orient these pairs from the layer with the triple to the one with the pair. They form the cycle 0→2→5→4→1→3→0.

Inside each layer choose a normalized set of three cyclic coordinates with all three unordered differences different. There are ten such sets up to translation. The two remaining nonzero unordered differences are assigned to the two double blocks in either order, giving twenty profiles per layer. A singleton can have origin zero prior to the relative-shift test.

## Encoding every possible five-transversal family

Give the five initially removed block representatives five row labels. Translate each of them independently to have zero coordinate in layer 0. The five coordinates in layer 2 must now be distinct. Common multiplication by a nonzero element, independent translation of the layer origin and permutation of the five rows reduce that set to one of the six affine classes of five-subsets of F11. List the coordinates in sorted order. By translating the remaining layer origins, the first coordinate in each of the six layer vectors can be taken as zero.

For any two layers, their five transversal differences are distinct. They determine exactly which other six differences need coverage. For each pair of proposed layer profiles, each remaining block containing both layers supplies a rectangle of differences B−A of its two canonical coordinate sets. A rectangle with any repeated difference is impossible. Independent relative shifts of these one or two rectangles must cover the required six-element complement. This is a necessary test; its use never requires relative shifts on different layer pairs to agree.

For the anchor pair 0,2, four of the six five-subset classes already fail that test for every pair of profiles. Each surviving class has exactly eight profile settings.

| Normalized anchor values | Candidate next vectors tried along the cycle | Simultaneous pair-compatible settings for all six layers |
|---|---:|---:|
| 0,1,2,3,5 | 62,400 | 0 |
| 0,1,2,3,6 | 67,680 | 0 |

The cycle implementation generates allowed difference masks on the next directed edge, permutes their four nonzero entries, and adds them coordinatewise to the previous layer vector. It checks each new vector and profile against every earlier layer.

The separate join implementation enumerates all 5,040 ordered length-five vectors with first coordinate zero and distinct entries. For each of the four remaining layers it keeps precisely those vectors and profiles compatible with both anchor layers. It then seeks a choice of one from each of these four domains compatible on every layer pair. The two classes require 40 and 38 search nodes after this filtering. Neither permits a complete choice. This proves the assertion before any agreement of relative shifts across different layer pairs is imposed.

Run `node five-transversals.mjs` to reproduce the canonical matrix, both searches, the layer-by-layer counts and the per-setting domain sizes in `five-receipt.json`. The unique matrix contains no further entirely transversal row, so selection of any five also covers a putative sixth. This is a restriction on direction designs with an eleven-action, not a resolution of their general existence.
