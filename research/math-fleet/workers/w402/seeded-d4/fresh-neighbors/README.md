# Shared fresh neighbors in the marked distance-four diagram

The original diagram has 803 visited boards. Each old vertex must fill its degree deficiency after allowing every eligible old neighbor. Any remaining deficiency requires distinct vertices outside the board. For each pair of deficient vertices, an old simple path of length 2, 6 or 14 excludes a shared outside neighbor because that neighbor would close a 4-, 8- or 16-cycle. The proposed Lean lemma records that implication by extending a simple path by one vertex.

The finite replay computes a clique of pairwise incompatible requirements and compares their total to the number of available labels. It also enumerates all placements of the remaining requirements on the at most eight outside labels, identifying permutations of unused labels. Every prospective edge is checked against all present simple paths of length 3, 7 and 15. A second common neighbor of the same pair is excluded by a 4-cycle. A real completion restricts to one of the enumerated partial assignments, so an empty enumeration rules out the board.

On the original 803-node depth-first trace the clique test rejects 294 boards, leaving a 761-node pruned tree after removing descendants. Full placement rejects 300 boards and leaves 753 nodes. The six further board positions are 194, 501, 647, 678, 700 and 757. These comparisons use exact graph search. The Lean path lemma and the pruning integration still need kernel verification. The official 338,847-byte candidate continues on its original independent run.

Run `node replay.mjs` from this directory to reconstruct every board from the original registered seed and compare the complete decision lists.
