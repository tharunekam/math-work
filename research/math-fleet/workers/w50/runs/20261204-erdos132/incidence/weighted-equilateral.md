# Exact square-class obstruction for weighted planar distance tables

This follow-up to ResidueTriangle.lean and the positive weighted Gram descent addresses the actual coefficient field in a weighted reconstruction. For Q_w(x,y)=x²+w y², w≠0, over a field of characteristic other than two, the existence of three sites with equal nonzero squared distance is equivalent to 3w being a square in the field.

Necessity: with A the determinant of the two anchored difference vectors, 4w A²=4d_ab d_ac-(d_ab+d_ac-d_bc)². If all three labels are t≠0, then (2w A/t)²=3w.

Sufficiency: given z²=3w, use the points (0,0),(2w,0),(w,z). The three distances are (2w)², nonzero. This witness uses no denominator, including in characteristic three.

Over an ordered coefficient field with w>0, a light coarse fiber containing all three edges of a noncollinear or collinear triple of distinct sites supplies two globally rare distances if 3w is nonsquare; this follows from the generic coarse-fiber counting lemma and the necessity above. Thus absence of sqrt(3) in the coefficient field by itself is not sufficient after weighted Gram descent: w=3 over Q gives a counterexample (0,0),(6,0),(3,3). The obstruction is invariant under rescaling the second coordinate by a nonzero coefficient-field factor, since w changes by a square. No universal existence of a light fiber or nonsquare weight is claimed. In particular, the theorem does not close the unrestricted root.

Replay exhausts all nonzero weights and all pairs of vectors anchored at the origin in six finite prime fields, including the characteristic-three case. It checks the exact determinant identity, the necessity implication, and both directions of nonzero equilateral realizability for each weight. These are arithmetic tests, not a Lean receipt. The stock toolchain is pinned independently from the unweighted gate; no duplicate verification of the earlier source is scheduled.
