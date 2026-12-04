# Addable edges on the five 12-support equality orbits

Scale weights to total 1. Let b be the minimum ordered edge quadratic form of a bounded half. Assume alpha=2/5 and b=1/25 on one of the five support orbits previously enumerated. If S' is any triangle-free graph formed by adding edges on this positive support, then b(S') >= b(S). If an original maximum independent set I stays independent, alpha(S')=2/5 and the Razborov alpha bound gives b(S')<=1/25. Consequently the necessary R0 eligibility and tie clauses also apply to that I in S'. This is an implication at the equality face only.

The script equality_augment.py uses equality_face.py from a5969a0637c8120fac4c6f870c2fdcb386ccf2a1. It enumerates every subset of addable edges, skips triangles, and tests each original maximal independent set for equality with exact Z3 QF_LRA arithmetic. Applying it to all representatives gives

support | triangle-free augmentations | only possible maximum I
24055 | 8 | 5127
22511 | 4 | 1320
22463 | 8 | 1336
16315 | 4 | 4739
16377 | 8 | 4801
23958 (nine vertex core) | 1 | 5126

For each support in the first five rows there is a sequence of three dominated-vertex folds where a vertex v is merged with u having N(v) subset N(u), and u and v have the same membership in the displayed I. The resulting graph is isomorphic to the common contracted Petersen graph on 23958, and the preserved I is the set C={1,2,10,12}. Its weighted mass is 2/5. Folding cannot reduce b by the weighted homomorphism pullback. Since alpha of the fold is between 2/5 (C is independent) and 2/5 (independent sets pull back), Razborov gives b<=1/25. Thus equality propagates to the fold.

Write h=11, x0=4,x1=7,y0=8,y1=14, with cell a00=1,a10=2,a11=10,a01=12. C is independent. h meets all four cells, and x_i,y_j meet just the corresponding row or column. The only edges among the five non-cell vertices are x0--x1 and y0--y1. All nine weights are positive. At equality R0 has an independent fill of mass >=1/10, and each positive member of any such eligible fill must have I-price 1/5. If one row has total <1/5, the opposite row has total >1/5, so the latter row vertex is not eligible. The strict-cheap row vertex can be adjoined to any eligible independent fill, since the rest of R0 has at most one independent column vertex and h is excluded. Its positive weight and price <1/5 contradict equality. Thus both rows have mass 1/5. The same proof applies to the columns. The cell weights therefore satisfy a00=a11=u, a10=a01=1/5-u, 0<u<1/5. The remaining non-cell mass is 3/5.

This is a five-dimensional necessary family for positive equality on the 12-support cases. It does not exclude all such weights or prove strictness. The finite Z3 checks here are not Lean certificates.