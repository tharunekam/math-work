# Three-dimensional sections have weight at most 31

Scope: regular elementary-abelian ternary translation witnesses at (2187,3,27), not unrestricted MO 460505. Inputs: CAP-SECTIONS.md, WEIGHTED-CAP-SECTIONS.md, THREE-SECTION-WEIGHT-34.md, NO-WEIGHT-38-TANGENT-MARGINALS.md and WEIGHT-37-SOLID-OVOID.md. This strengthens THREE-SECTION-WEIGHT-33.md without assuming a blocking plane or excluding the last W=37 solid type.

**Theorem.** Every vector three-space R has W(R)<=31. The associated rank-seven ternary length-108 code therefore has fourth generalized Hamming weight at least 77.

Suppose W=W(R) is 32, 33 or 34. By the host-section bound R is not a host. Its short cap has n=3 or 4 points. Let b,c,d count hosts meeting R in vector dimension 2,1,0 respectively. Then 4b+c=13+3W and b+c+d=109, hence d=3(b-(W-32)). Each of the b crossing lines has a nonshort footprint of size at least two. For n=4 this forces b<=4; for n=3 five lines would require all five footprints to have size two, impossible with only three short pairs. Thus b<=4 in either case.

Call a host exceptional if it contains no short direction of R, including disjoint hosts. Let E be their number. The nonshort points of R belong to exactly one host each. Every crossing line consumes at least two such points, and a crossing with no internal short consumes four while counting once toward E. Therefore
    E <= d + 13-n-2b = 13-n+b-3(W-32).
Every exceptional host contains exactly four short directions, all outside R. So the total incidence budget between exceptional hosts and positive exterior shorts is at most 4E.

For a positive exterior short t, write e(t) for its number of incident exceptional hosts. Other incident hosts each consume a nonempty set of internal short labels. These sets are disjoint, since two hosts cannot share both t and an internal short. Consequently
    e(t) >= 1+3w(t)-n.
For n=3 and w(t)>=1 this is at least w(t). Thus the exterior weight 108-W is at most 4E<=56, a contradiction. We can assume n=4.

There are forty four-dimensional extensions U of R, and their exterior projective charts partition all directions outside R. Each has exterior weight M=W(U)-W<=36-W<=4, since a solid of weight 37 cannot contain a three-space of weight >=32. Every chart is an affine copy of F3^3, with the internal quadrangle as four short directions at infinity. We bound its exceptional incidence cost C=sum e(t) over positive exterior shorts.

## Collision rule for the internal quadrangle

An internal short label s used by a host through an exterior short t gives an entire affine line through t parallel to s in the host. Distinct exterior shorts t,u have a nonshort difference direction, by the global projective cap property. Every nonshort direction of PG(R) belongs to a secant of the quadrangle. If this secant has endpoints s_i,s_j, the lines through t parallel to s_i and through u parallel to s_j intersect in a point p distinct from t and u. When both these labels are used, their two hosts must be the same: otherwise p would be short, and the three distinct short directions t,p,s_i would be projectively collinear. The same rule applies with the labels interchanged. In particular any common host in this rule contains both internal short labels.

Call a weight-one exterior short saturated when e(t)=0. Its four incident hosts each use exactly one internal label. Call it almost saturated when e(t)=1. Its three nonexceptional hosts either use three singleton labels (type A, one missing label), or use all four labels with exactly one two-label host (type B).

A saturated point cannot coexist in one chart with any other saturated or almost-saturated point: choose a secant containing the difference direction, and orient its endpoints so the other point uses its endpoint (it uses at least three labels). The collision rule would require a common host with two labels, impossible at the saturated point. Thus at most one saturated point occurs.

There are at most two almost-saturated points in any chart. To prove this, first suppose one is type B. For any other almost-saturated point the same orientation argument forces a common two-label host, which must be the unique such host of the type B point. This host contains four shorts total, two internal and exactly two exterior. Therefore it permits at most one almost-saturated partner. If there are three or more almost-saturated points, all are type A.

For two type A points, no host through either can contain two internal labels. For every secant containing their difference, the collision rule forbids both possible orientations. With one missing label per point, this can happen only when both miss the same endpoint of that secant. A difference lying on two opposite secants is impossible, because their endpoint pairs are disjoint. Thus any pair of type A points misses the same internal label, and its difference is on one of the three uniquely covered nonshort directions of secants incident to that label.

Those three directions are linearly independent. Indeed normalize the quadrangle to e1,e2,e3,e1+e2+e3. For the label e1 the three directions have representatives (1,2,0), (1,0,2), (1,2,2), with determinant nonzero modulo three. Projective transformations permute the four quadrangle labels, giving the result for every label. Alternatively their little-endian ternary labels for the four cases are respectively (5,11,14), (5,15,16), (11,15,17), (14,16,17), each spanning all 27 vectors. Three distinct affine points with differences in three independent directions must be collinear: otherwise two differences based at the first point lie along different independent directions, and their difference lies along none of the three. Collinear triples of exterior shorts are forbidden. This completes the bound of two almost-saturated points.

## Exact small weight cost

For any point of weight w>=2, e(t)>=3w-3. If no saturated point occurs, every weight-one point has cost at least one, and at most two of them can have cost exactly one. This gives C>=M for M<=3. For M=4, a heavy point contributes at least its weight plus one, so C>=5; if all four weights are one, the almost-saturated bound gives C>=6.

If a saturated point occurs, every other weight-one point costs at least two, and heavier points still cost at least 3w-3. For M=2 the remaining weight one costs at least two. For M=3 the remaining weight two costs at least three (one heavy point) or four (two weight-one points). For M=4 the remaining weight three costs at least six (one weight-three point), five (weight two plus one), or six (three weight-one points). Therefore in every case
    M=0,1,2,3,4: C >= 0,0,2,3,5 respectively.
In particular 2C>=3(M-1) uniformly.

Summing over the forty disjoint exterior charts yields
    2 sum C >= 3(108-W-40)=3(68-W).
But sum C <= 4E <= 4(13-3(W-32)), so
    W=32: sum C>=54, at most 52;
    W=33: sum C>=53 (integral), at most 40;
    W=34: sum C>=51, at most 28.
All are contradictions. Therefore W(R)<=31.

The argument is self-contained given the earlier section bounds. A separate exact coordinate enumeration confirmed all nine nonshort secant directions, the three opposite-pair double intersections, and rank three of the unique-direction triples at each of the four labels. An integer check of all feasible b=0..4,d>=0 for W=32..34 confirmed the final inequalities. No additional geometric search assumptions, new Lean-kernel acceptance, or root resolution are asserted. No constructive reservation is changed.
