# The diameter cycle in odd order

Take 2k+1 sites in cyclic order. Two chosen edges with disjoint endpoints alternate. Assume each block of k+1 consecutive sites contains a chosen edge. Then the chosen edges are exactly all chords of step k.

For an edge with forward endpoints a<b write its span b−a. If this span is smaller than k, the k+1 consecutive positions b+1 through b+k+1 all lie strictly between b and a+2k+1. Their guaranteed internal edge has both endpoints strictly on the other arc of the original edge, contradicting alternation. Thus every edge of positive forward span has span at least k. In each block a through a+k the only possibility is consequently its two end positions a and a+k. Both orientations of an edge have span at least k, and their spans sum to 2k+1. This gives exactly the two permissible forward spans k and k+1.

The statement applies to diameter endpoints mixed with arbitrary isolated positions. It uses only the block hitting property. In a five-distance set of eleven sites, absence of a six-site four-distance subset implies that hitting property for its diameter. At order 2k+1 the same inference uses a k+1-site subset missing any one of the global distances. All geometry enters through alternation of disjoint diameter edges, proved by the two coordinate comparisons in [DiameterSeparation.lean](DiameterSeparation.lean).

The uniform arithmetic proof is in [OddDiameterIntervals.lean](OddDiameterIntervals.lean). The independent eleven-site search at c34e5364c8d0bbec7f035fb52bb3a13b626c846d gives the same cycle.
