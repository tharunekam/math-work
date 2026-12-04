# Exact five-site certificate

For five sites, fewer than two rare distances entails at most two realized distances by the ordered-pair budget. One of them occurs on six or more of the ten unordered pairs. Color the remaining pairs light and normalize squared distances so the more frequent value is 1 and the other is x>0. The ten bits are indexed by lexicographic pairs of the labels 0 through 4.

Every coloring with at most four light edges has a witness of one of the following kinds.
- Two vertices both have the other three as neighbors at the frequent distance. Two circles with distinct centers cannot have three intersections.
- Four vertices have all six edges at the frequent distance. Their scaled three-vector Gram determinant is 4 and cannot vanish in the plane.
- One quadruple requires x²−4x+1=0. Another requires x∈{3,2,1/2}. These requirements are incompatible.

The source FiveColors.lean constructs the 64 four-site determinant expressions (one for each six-bit choice) and tests all five-site colorings by finite kernel computation. All geometric, graph-enumeration and finite-set steps were compiled together by Lean 4.33.1 against the exact upstream definitions. FiveMain.lean proves two_rare_of_card_five; ../six/SixMain.lean proves the corresponding theorem at six sites by the deletion and perpendicular-bisector argument. See the checker receipt linked in the worker state. The mathematical cases and prior formal work are cited in the packet README. The unrestricted theorem remains open.
