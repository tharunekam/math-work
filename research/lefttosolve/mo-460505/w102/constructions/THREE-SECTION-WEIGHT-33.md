# Three-dimensional sections have weight at most 33

Scope: regular elementary-abelian ternary translation witnesses at (2187,3,27), not unrestricted MO 460505. Uses the previously proved host-section packing bound, THREE-SECTION-WEIGHT-34.md, WEIGHT-37-SOLID-OVOID.md, and NO-WEIGHT-38-TANGENT-MARGINALS.md.

**Theorem.** Every three-dimensional vector subspace R has W(R)<=33. In particular the associated ternary rank-seven length-108 code has fourth generalized Hamming weight at least 75. This does not require closing the remaining weight-37 solid type.

Suppose W(R)=34, the only remaining value above 33. R cannot be a host, since hosts have weight at most 30. Its number n of short directions is three or four (each weight <=12 and a projective plane cap has at most four points). There are 40 four-dimensional extensions U of R. Their weights sum to 40*34+74=1434. None can have weight 37, since every three-space inside a weight-37 solid has weight <=31; all have weight <=36. Consequently at least 34 extensions have weight 36. Call these high extensions. Their exterior projective points are pairwise disjoint.

## Every host meets R

Suppose a host H is disjoint from R. Its image in the four-dimensional vector quotient V/R has dimension three. Thus H meets precisely 13 of the 40 extensions and misses 27, at least 21 of which are high.

For a high extension U missing any host, let d>0 count the disjoint hosts. If U contains a host then the host-section packing bound gives W(U)=27+b-d/3 with b<=9, impossible for W(U)=36 and d>0. Otherwise W(U)=23+b-d/3, hence b>=14. All caps of size <=9 have no fourteen-line nonshort footprint packing (the two independently replayed packing theorems). Therefore U has ten shorts. Each such high extension would contribute at least six shorts outside R, giving at least 126 distinct exterior shorts, more than the available 112-n. Contradiction.

Hence d_R=0. The incidence equation for R, with b_R its dimension-two intersections and c_R=109-b_R, is 4b_R+c_R=13+3*34=115. Thus b_R=2. Their nonshort footprints are disjoint, each of size at least two. The number of hosts meeting R in a nonshort singleton is therefore at most 13-n-4=9-n. Call these exceptional hosts. Each contains precisely four short directions, all exterior to R. The total number of incidences (exceptional host, exterior short direction) is at most 4(9-n).

## Every high extension requires an exceptional incidence

In each high U the exterior weight is exactly two. A positive exterior short t has d(t)=1+3w(t) incident hosts. Each such host meets R, and any one that meets R at a short consumes at least one of the n internal short labels; no two can consume the same label, since two hosts cannot share both t and a short of R. Every other incident host is exceptional: a dimension-two intersection with R without a short cannot occur, because the two dimension-two host intersections in R meet in a projective point, necessarily a short (a nonshort belongs to only one host).

If n=3, each positive exterior short needs an exceptional host because d(t)>=4. If n=4 and the exterior weight two is concentrated at one point, d(t)=7>4 likewise forces an exceptional host.

The only outstanding case has n=4 and two distinct exterior shorts t,u of weight one. Suppose neither has an exceptional host. Each then has exactly four incident hosts, each consuming exactly one of the four internal labels, and all four labels are used. Let s_1,...,s_4 be the quadrangle in the projective plane PG(R). Identify the exterior chart PG(U) minus PG(R) with an affine copy of F3^3, using a fixed nonzero quotient representative. The four affine lines through t parallel to s_i are each contained in the corresponding host, and likewise the four lines through u.

The projective direction of t-u is nonshort (otherwise t,u and that short at infinity form a collinear triple). The six secants of a quadrangle in PG(2,3) cover all nine nonshort points: there are twelve nonshort incidences, with three opposite-side intersections each counted twice, and no other overlap. Thus t-u is a linear combination of two distinct internal short vectors s_i,s_j with both coefficients nonzero. The line through t parallel to s_i and the line through u parallel to s_j intersect in an exterior point p distinct from t,u. Their containing hosts are distinct: a common host would consume both s_i and s_j for t, whereas its four incident hosts each consume exactly one internal label. Hence p lies in at least two hosts. It must be short, and its degree 1 modulo three gives positive weight. This contradicts the fact that t,u exhaust the exterior weight two.

In all cases each high extension requires at least one incidence between a positive exterior short and an exceptional host. The incidences for different high extensions are distinct, because the exterior points belong to unique extensions of R. But there are at least 34 high extensions and at most 4(9-n)<=24 exceptional incidences. Contradiction.

This proves W(R)<=33. The proof is mathematical and conditional; it uses the earlier exact footprint packing results, not an additional computational assumption. No root solution or Lean-kernel acceptance is asserted. No constructive interval is touched.
