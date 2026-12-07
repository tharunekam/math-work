# Faithfulness on the eleven groups at minimum support

Suppose a 66-point direction design with a parallel class of eleven six-point groups admits an order-three automorphism with two three-cycles on each group. If its projection uses seventeen distinct group supports, **every automorphism of the 22-point projected structure is determined by its permutation of the eleven groups.** In particular, its automorphism group embeds in the corresponding weighted automorphism group of order 120, 60, 24 or 12 in the [equality classification](seventeen-support-classification.md).

The eleven groups can be recovered from the projection because the two members of each group lie in no common row, while cross-group pairs occur three times. A symmetry fixing every group interchanges the two members of some subset. The [general switch count](seventeen-support-global-interchange.md) permits only ten or eleven interchanged groups for a nonidentity. Both cases force every support multiplicity to be even, so only the two equally weighted arrangements can occur. The same result already excludes switching all eleven.

## Ten interchanges

Fix the group $v$ whose two points are both fixed. A row orbit consists of two rows opposite on every moved group. Where the row meets $v$, its two representatives have the same bit. There are 22 base row pairs. Twelve base rows contain $v$. Choose six of them to take the second bit. For every other group $j$, exactly three chosen rows must also contain $j$. Reversing the bit at $v$ fixes the first of the twelve choices to zero without loss.

For the other ten columns the same signed enumeration requires exactly three disagreements in the six base positions shared by each pair. It also discards any pair of base rows already agreeing or disagreeing in four moving groups. Develop both members of each pair after adding the bit at $v$, and check every intersection against the full bound of three. Point orbits of the known common-block stabilizer reduce $v$ to five possibilities in all.

| Arrangement order | Fixed group | Orbit size | Candidate splits at that group | Developed presentations | Distinct binary projections |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 120 | 0 | 10 | 8 | 21,504 | 4,512 |
| 120 | 10 | 1 | 11 | 12,288 | 2,176 |
| 24 | 0 | 3 | 16 | 219,136 | 63,872 |
| 24 | 2 | 6 | 12 | 47,616 | 15,296 |
| 24 | 6 | 2 | 8 | 9,216 | 3,264 |

For each of these 89,120 distinct projections, the three occurrences of a cross-group binary pair require their differences of ternary labels to be the three field elements. The differences must sum to zero and the first two must differ. The [ternary lifting argument](cyclic-binary-shadow.md) explains this necessity independently of whether a binary symmetry lifts. Spanning-tree normalization fixes the independent origins of the row and point labels.

In four of the five cases, the homogeneous equations imply at least one forbidden equality in every projection. The exceptional fixed group 10 leaves 128 projections with no individually forced equality. Each has residual dimension five. Checking the 242 nonzero vectors of its five-dimensional ternary parameter space gives at least 58 forbidden equalities for every vector, and the zero vector has all 220. Therefore none of the five cases lifts.

The [checker](seventeen-support-group-kernel.mjs) reconstructs the fixed splits, signed columns, developed tables and full ternary reductions. Run `node seventeen-support-group-kernel.mjs`, or pass one case number from 0 through 4. The [receipt](seventeen-support-group-kernel.json) records the exact rank distributions after deduplicating the binary point labels. The existence of a seventeen-support 66-direction design with a faithful projected symmetry group remains open here.
