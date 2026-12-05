# How many rooted charts must change up to endpoint identification?

On each 133-block positive construction, every balanced continuation must change at least four of the current projected local chart assignments, even when both signed endpoints can be exchanged independently on every block-direction incidence. This strengthens the single contradiction for each model in the sibling checks directory. Each row below counts disjoint inconsistent parity cores. Changing the signed STS by endpoint swaps within any number of rooted blocks cannot remove an obstruction with its entire projected charts retained up to those swaps.

| Rooted packing | Disjoint parity contradictions | Candidate supports of complete external 13-point sections | Maximum simultaneous signed external planes with all internal direction pairs already covered |
|---|---:|---:|---:|
| 119 | 1 | 4 | 8 |
| 129 | 2 | 1 | 2 |
| 130 | 3 | 1 | 2 |
| 131 | 3 | 1 | 2 |
| 133, source 2 | 4 | 1 | 2 |
| 133, source 3 | 4 | 1 | 2 |

For each set of local charts in a parity core, the verification enumerates every six-direction relative flip on each tetrahedron used by the core. The selected necessary equations sum to zero on the left and one on the right. The supports of distinct cores are disjoint, so their lower bounds add. The six files ending in cores.json contain the equations. Run `python replay_cores.py 133a 133b 119 129 130 131` and compare with checked.json. The 42 and 41 changes required for the two original fixed signed gluings are proved separately in the sibling checks packet.

## Exact section multiplicities with the presently covered pairs

Every existing physical 13-point section projects to a thirteen-set with all internal pairs covered by direction blocks, and every intersected direction block has 0, 1 or 3 points in that set. The reused W124 exhaustive direction-set program lists every thirteen-set meeting those necessary conditions. The search on the two 133-block companions examines 250277 and 249484 nodes and returns exactly one set in each case. Compile `all_projections.cpp` with `g++ -O2 -std=c++20 -mpopcnt` and supply the relevant sibling model's directions.txt on standard input. Files ending in projections.json are the resulting complete lists.

For any three full signed sections over the same thirteen-set, at least two of their endpoint choices agree at each direction. The three pairwise agreement counts therefore sum to at least thirteen. Distinct balanced planes share at most three points, so those counts sum to at most nine. The stock Lean theorem W247.BinaryLifts.atMostTwoSections formalizes the contradiction. The positive gluings already reach the resulting upper bounds for all six packings. Added direction blocks could supply new projection supports covering currently missing direction pairs.

In a full balanced geometry on 133 points, the 1320 external planes at one root would therefore require at least 660 distinct thirteen-direction supports. Each noncoplanar triple of directions would require at least four distinct supports to realize its eight signed endpoint triples. The 1320 count follows because every point lies on 143 thirteen-point planes, so there are 133×143/13=1463 planes total and 143 at the chosen root. The eight signed choices each determine a different external plane by the original root-plane condition. This argument does not assume a group action on the direction design.
