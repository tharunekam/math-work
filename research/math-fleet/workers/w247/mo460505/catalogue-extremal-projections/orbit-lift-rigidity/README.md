# Order-three and order-two orbit placements of the four published 66-point direction designs

The three classical 2-(66,6,1) designs admit a group of order 39. In each design choose the order-three automorphism specified by the verifier. Retain the permutation on the 66 points, the two fixed blocks, and the multiset of point-orbit labels in each remaining block orbit. Discard the coordinates of all entries within their three-point orbits. **Every assignment of new coordinates giving a 2-(66,6,1) design is isomorphic to the starting design.** The same conclusion holds separately for each of the three involutions in the displayed order-20 group of the fourth published design, with its fixed blocks and order-two orbit labels held fixed.

Consequently the four direction-design exclusions in the adjacent fourth-published-design census also apply to every complete lift of these six orbit profiles. The conclusion allows reassigning coordinates independently in every representative block. It covers the stated fixed profiles, and makes no assumption about the automorphism group of an arbitrary 133-point geometry.

## Three-point orbits

There are three fixed points, twenty-one nontrivial point orbits, two fixed blocks and forty-seven ordinary block orbits. Assign an unknown coordinate in F3 to each of the 270 nonfixed entries of the latter representatives. For each pair of different nonfixed point orbits whose pairs are not already in a fixed block, collect the three phase differences at their three occurrences. A full design needs these differences to be 0,1,2 in some order. Over F3 this is exactly their sum being zero and the first two differences being unequal. For each doubled occurrence of a single point orbit the two corresponding coordinates must differ. Differences involving fixed points are already determined by the profile. Developing the proposed rows and directly checking all 2,145 unordered pairs supplies a separate positive test.

The coordinates may be translated independently within each point orbit. A separate common translation of every entry in any one block representative changes only the choice of that representative. A spanning forest of the bipartite incidence graph between block orbits and nonfixed point orbits uses these translations to set 67 entries to zero. The verifier takes the kernel of the linear sum equations and these gauge equations over F3. In every one of the eighteen doubled occurrences, exchange the two unlabelled entries when necessary to normalize their difference to 1. This normalization survives changes of gauge. After these steps the affine dimensions are respectively 3, 1 and 1. Test every vector of the remaining affine space against all the nonzero differences. Just two survive in each design. For all six survivors a listed permutation takes all 143 developed blocks onto the original catalogue.

## Two-point orbits

The fourth design has the three involutions indexed 5, 10 and 15 in its displayed C10 × C2 group. A nonfixed block cannot contain a full two-point orbit, because it would then share that pair with its distinct translate. For every pair of nonfixed point orbits that occurs in ordinary block orbits, the two occupied differences must have opposite binary coordinates. Relative to the original design the four affected coordinate flips therefore have even sum. Fixed points and fixed blocks require no further coordinate conditions. We compute the kernel modulo simultaneous translations of all occurrences of each point orbit and simultaneous flips of each representative. The three quotient dimensions are 0, 1 and 1. Both nonzero classes also develop designs explicitly isomorphic to the original. These are genuine labelled changes, including examples replacing 100 or 60 of the 143 blocks.

## Exact receipts

| Profile | Free entries | Linear dimension after gauge | Dimension after doubled-entry normalization | Admissible representatives | Verified isomorphic |
| --- | ---: | ---: | ---: | ---: | ---: |
| Denniston / catalogue 1, order 3 | 270 | 21 | 3 | 2 | 2 |
| Catalogue 2, order 3 | 270 | 19 | 1 | 2 | 2 |
| Catalogue 3, order 3 | 270 | 19 | 1 | 2 | 2 |
| Fourth design, involution 5 | 360 | 0 | 0 | 1 | 1 |
| Fourth design, involution 10 | 360 | 1 | 1 | 2 | 2 |
| Fourth design, involution 15 | 360 | 1 | 1 | 2 | 2 |

Run `node verify.mjs` from this directory and compare its six JSON lines with `receipt.jsonl`. The classical block and generator inputs are the adjoining small-trade-distance census inputs, and the fourth design is developed from the eleven Banakh–Hetman–Ravsky block representatives already verified in fourth-published-design. The supplied point permutations are checked on every block.
