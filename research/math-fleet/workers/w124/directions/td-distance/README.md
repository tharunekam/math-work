# Distance from a transversal design on six groups of eleven

**Theorem.** Let T be any TD(6,11) on six groups of eleven points. A Steiner 2-(66,6,1) design on these points contains at most 93 of the original 121 transversals. Equivalently, at least 28 of the transversals must be removed. This applies to nonlinear transversal designs as well as to the field construction. The theorem establishes a lower bound; attaining 28 remains open here.

Let d be the number of original transversals omitted by a putative complete design. There are 143 blocks in that design and 13 through each point. Retaining 121−d transversals leaves R=22+d new blocks. In each group G the new blocks account for 11·13−(121−d)=R point incidences. All 55 pairs of G still require coverage. Restrict every new block to G and retain intersections of size at least two. These restricted subsets cover each pair of G exactly once. Their total incidence count is at most R, since singleton intersections may also occur.

## Five and six points on one restricted subset

Let L be a restricted subset of size s∈{5,6}, and U its complement in G, of size u=11−s. For each x in L, the other restricted subsets through x that meet U partition U. They meet L only at x by uniqueness of pairs. Let T be the total number of parts in the s partitions. An m-point part saves m−1 parts relative to singletons, and uses at least m−1 distinct pairs of U. No such pair occurs twice across the s partitions. Thus su−T≤binom(u,2). Counting L and the restricted subsets in the partitions gives at least s+su+T incidences, where additional subsets wholly in U can only increase the count.

| Size s | Outside u | Cross incidences su | At least T parts | At least R incidences | At least d deletions |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 6 | 30 | 15 | 50 | 28 |
| 6 | 5 | 30 | 20 | 56 | 34 |

The local minima are sharp as pairwise-balanced packings on eleven points. For s=5 use the five perfect matchings of K6 as the partitions at the five points of L. For s=6 use the five near-perfect matchings of K5, with each bye as a singleton, and one additional partition of all singletons. The independent group checker lists the rows, verifies every one of the 55 pairs, checks the saving inequality on every partition of 5 and 6 points, and reproduces the incidences in the table.

## Six groups together

Assume d≤27. Every intersection with any group has size at most four. At most six of the restricted subsets in any one group can have size four. In fact, seven putative four-subsets give 28 incidences across 11 points. If a point has degree r among these seven, then 4r≤r(r−1)+6. Summing gives at least 46 ordered coincidences between four-subsets. Distinct four-subsets share at most one point, giving at most 7·6=42. This contradiction proves the bound of six.

A new block with group sizes 4+2 accounts for seven within-group pairs. The sizes 4+1+1 and 3+3 account for six each, and every other partition of six into parts of size at most four accounts for at most five. Across six groups there are at most 36 four-intersections, so the 330 required within-group pairs obey 330≤6R+36. Thus R≥49. Since d≤27, equality R=49 holds. All 36 four-intersections must occur in different 4+2 rows, and all the other 13 rows must be 3+3. In particular every group has exactly six four-intersections, and no group has a singleton intersection. Let n2,n3 count rows meeting one fixed group in two or three points. Its pair count gives n2+3n3=19 after subtracting the 36 pairs on its four-intersections. Its incidence count gives 2n2+3n3=25 after subtracting their 24 points. Thus n2=6 and 3n3=13, an impossibility.

The Lean source checks the finite part-saving and point-degree inequalities, both large-intersection cutoffs, the classification of high-contribution row shapes, the global equality case, and the final incompatibility. Its final theorem takes the geometric counts derived above as hypotheses. The complete design-theoretic argument is given in this document. The pinned official Lean 4.33.1 checker used warnings as errors; its version, release digest, source digest, command, and axiom listings are in the receipt.

## Projected STS(13) in the field-linear construction

Model the 66 direction labels as the eleven noncentral points on six projective lines through a center O in PG(2,11). Each line not through O meets each group once, giving the 121 transversals of the field-linear TD(6,11). If a partial packing retains all of them, every further row lies inside one group: every pair from different groups already occurs on a retained transversal. At most two six-subsets of an eleven-point group can have pairwise intersections of size at most one. Indeed two such subsets intersect in one point and cover the group, so a third would have at most two points.

Suppose a thirteen-point section has all 78 of its pairs covered and all section intersections of sizes zero, one or three. If it selects m points from a group, their pairs must be covered by at most two triples supplied by intra-group rows. For m≥5 there are too many pairs. For m=4 the two required triples share at least two points and repeat a pair. The value m=2 would require a third selected point on its unique group row. Thus m is zero, one or three. Every projective line through O meets the section in zero, one, or three, as does every other line by the condition on the retained transversals. The section's 26 three-point lines would furnish one of the two isomorphism types of STS(13) as a configuration in PG(2,11).

Both catalogued types were tested. A projective frame consists of four points with no three collinear. Every ordered projective frame can be carried to the three coordinate points and (1,1,1), by first taking the three points as a basis and then rescaling the three basis vectors. Each checker fixes one frame and exhausts all remaining projective point assignments, requiring determinant zero precisely on the designated triples. The first uses pair-line bit masks and minimum-domain branching. The independent implementation chooses another frame and uses individual determinants and a fixed insertion order. Both verify there are zero embeddings of each type. This excludes even a single completely realized projection in this specific field-linear packing with all its transverse rows retained.

The classification of the two STS(13) designs and the catalogue source are external inputs. The block records are bundled and the independent checker verifies every pair of each input. Source: https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des

## New mixed rows in the field-linear TD

A noncollinear candidate six-block consumes at least five original transversals through its cross-group pairs. The supplementary program exhausts all normalized six-point sets with a frame. Any spanning six-point set without a frame consists of five points on a line and one off it: take a noncollinear triangle; all further points must lie on triangle sides, and points in the interiors of two sides give a frame with the opposite vertices. In the five-collinear case there are six secants (the original line and five lines through the outsider). A center off the set lies on at most one of the five lines through the outsider, and if on the original line it is distinct from all five chosen points; it can then lie on one of the five lines only at a chosen point. Thus the minimum number of noncentral secants is five. For the framed case the program checks every possible center off the six-set. It finds the same minimum. This local edit statement is independent of the unconditional 28-row completion obstruction.

```sh
python3 -B group-check.py > replay-group.json
cmp replay-group.json group-receipt.json
python3 -B represent.py 11 rooted-input.des > replay-embedding.json
cmp replay-embedding.json represent11.json
python3 -B represent-independent.py rooted-input.des > replay-independent.json
cmp replay-independent.json represent11-independent.json
python3 -B td-edits.py 11 > replay-geometry.json
cmp replay-geometry.json td-edits11.json
```
