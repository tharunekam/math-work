# Six private identifications attain three full central pencils

This is a second, 65-direction realization of the eight-section incidence template. The first fifteen unpaired directions are fixed. The remaining 56 section entries initially carry distinct private labels. Pair exactly six pairs of private labels, using opposite physical endpoints. The resulting eight signed Steiner planes meet 65 root rays. Their projected constraints can be extended simultaneously to all 13 blocks through each of directions 1, 2 and 3. The exact 36 distinct direction blocks and one complete physical filling of each appear in `witness.json`.

## Minimum within this label scheme

For each central direction, form a graph on the other labels. For every projected section line through the central direction, join its other two labels. All vertices of a connected component lie in the same rooted six-direction block through the central direction. Before pairing private labels, each graph has 24 components of size two, four of size three, and two of size five. The two size-five components involve only the fixed initial fifteen labels and already occupy two blocks entirely. The other 28 components must fit in eleven blocks with five remaining positions apiece.

A private label identification can reduce the number of components by at most one. Each final component still contains an edge with distinct endpoints, since no two endpoints of a non-root plane can lie on the same root ray. A block of five available positions can therefore hold at most two components. At least six private identifications are necessary, because 28 − 2·11 = 6. The six disjoint identifications in this file attain the bound simultaneously on all three pencils. They are written using the original 71 labels.

## Physical lines and scope

Points are 0 through 132. Signed direction +d denotes point 2d−1 and −d denotes 2d. The root line is [0, 2d−1, 2d]. Each of the eight external planes uses the 26 template triples, indexed from zero. The six root lines on a direction block plus its 20 listed transverse lines give another complete Steiner triple system of order 13. The 66 root lines and 44 planes yield 874 distinct physical lines covering 2,622 distinct physical pairs out of 8,778. Each of points 0, 1, 2, 3, 4, 5 and 6 already lies on all 66 required lines of its point star.

The particular choices of 36 physical fillings in the file force a 14-point hull from [1,3,16]. Thus these selected fillings cannot extend further to a full solution of MO-460505. Whether some other choices of the physical fillings can extend this new 65-direction template remains open. The separate obstruction for the original 60-direction template does not apply directly.

Run `node verify.cjs` to reconstruct the 874 rows, test pair uniqueness, check every plane and the three pencils, and verify the overflowing triangle.
