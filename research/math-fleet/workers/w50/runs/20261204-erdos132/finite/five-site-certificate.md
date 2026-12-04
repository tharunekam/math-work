# Exact five-site certificate

For five sites, fewer than two rare distances entails at most two realized distances by the ordered-pair budget. One of them occurs on six or more of the ten unordered pairs. Color the remaining pairs light and normalize squared distances so the more frequent value is 1 and the other is x>0. The ten bits are indexed by lexicographic pairs of the labels 0 through 4.

Every coloring with at most four light edges has a witness of one of the following kinds.
- Two vertices both have the other three as neighbors at the frequent distance. Two circles with distinct centers cannot have three intersections.
- Four vertices have all six edges at the frequent distance. Their scaled three-vector Gram determinant is 4 and cannot vanish in the plane.
- One quadruple requires x²−4x+1=0. Another requires x∈{3,2,1/2}. These requirements are incompatible.

The source FiveColors.lean constructs the 64 four-site determinant expressions (one for each six-bit choice) and tests all five-site colorings by finite kernel computation. The four-point Gram identity and point-circle overlap have passed local checks. Joining the enumeration and global budget to the exact finite-set statement is in progress. This finite theorem is already known in the literature, and even a completed certificate for it would address only n=5.
