# Near-diagonal sparsity in the integrated regular hull

2026-12-14. w57 supporting checkpoint. Written mathematics, not full Lean verification. Uses the conditional regular-hull and exact track-pair theorem in INTEGRATED-REGULAR-HULL.md (7ba189f9af40c84fe76d0d6b8cf52f86fdd6b621). The same substantive hypotheses apply: connected strict unit-sided hull, strictly convex bounded faces, integrated line-class indicators, original global optimality (or original-coordinate skeleton with all external constraints made strict by the prior written mobility result). No claim of these hypotheses for arbitrary original optimizers.

Let D>=160 and r be the number of integrated line classes. Then their angles are equally spaced mod pi, the hull is a regular 2r-gon, and D=1/sin(pi/(2r)). In particular r<=pi*D/2 by sin x<=x. Each pair of classes meets in exactly one bounded face.

## 1. Only O(D) short rhombus diagonals

A nonunit diagonal of a unit rhombus with length d in (1,1+8/D] is necessarily its short diagonal. The acute line angle theta satisfies pi/3<theta<pi/3+48/(5D), by the earlier derivative estimate (NEAR-TRACK-CYCLES / 700ee5d320320a33ec7554062740f477ff7b0752). The integer angular separation j of the corresponding regular direction classes therefore satisfies
    r/3 < j < r/3 + 48*r/(5*pi*D) <= r/3+24/5.
There are at most five integers in this interval. For each j<r/2 there are exactly r unordered class pairs at that separation (at j=r/2 there would only be r/2; the bound still holds). Thus there are at most 5r such unordered pairs in the whole geometry.

Each class pair meets in just one face, so there are at most 5r qualifying rhombi and at most 5r qualifying distinct original short rhombus diagonals. This bound is on original labels, not on a perturbed optimizer. In particular any verified original matching M with m>n/19 and lengths in (1,1+8/D] has
    m_nonrhombic_or_exterior > n/19 - 5r >= n/19 - 5*pi*D/2.
The same estimate holds for disjoint original almost-unit triangles localized to rhombi. The conditional model cannot place an extensive fraction of the bulk matching in near-60-degree rhombi as D grows (n is at least pi*D^2/(2*sqrt(3)) by the triangular-lattice averaging comparison in the prior work).

## 2. Only O(D) matched near edges with a two-contact witness in the skeleton

Suppose a matching edge xy has a two-unit-edge path x-z-y in the integrated graph G. Its near triangle is nondegenerate; no original site is in its open interior by the earlier near-triangle localization proof. Its sides cannot cross any original unit edge with disjoint endpoints, because their length is at most 1.05<sqrt(3). Hence the triangle interior lies in one face of G. Moreover it cannot be in the unbounded face: both unit sides and the entire triangle are in the convex hull, whose boundary is a unit-edge cycle. The two unit sides are consecutive boundary edges of that strictly convex bounded face. If their oriented angle is beta (the turning angle on x-z-y), then d=|x-y|=2 cos(beta/2), hence beta<2pi/3 and the acute line angle is theta=pi-beta=2 arcsin(d/2). The latter is again in (pi/3,pi/3+48/(5D)); the equality uses d<=1.05, which gives beta>pi/2. The same five-offset class-pair count applies.

At a face with more than four sides each specified pair of distinct unoriented directions occurs on four boundary edges, one of each orientation. They can be incident at no more than two polygon vertices: in a cyclic boundary of length>=6 two distinct pairs of antipodal edge indices can be adjacent at most twice (opposite incidences). In a quadrilateral there can be four adjacent incidences but only one near nonunit diagonal, since the other diagonal is at least sqrt(2). Thus at most two distinct qualifying near diagonals can arise from a particular direction pair, which is available in exactly one face. Consequently no more than 10r original nonunit near matching edges can have a two-contact witness in G. For the version where G is all original unit contacts, at least
    m_no_two_contact_path > n/19 - 10r >= n/19 - 5*pi*D
of the verified matching edges have original contact graph distance at least three (or infinity if one works in a skeleton rather than the full connected graph). For the skeleton-only version, the no-two-contact conclusion is only with respect to G; external original sites may create other two-contact paths. The bound remains valid for all matched edges when counting those with a two-contact witness inside G.

This uses exact class integration to transfer regular-hull direction information to the interior. A regular hull alone would not justify the conclusion. It shows that in this conditional model the bulk matching is necessarily supported by longer/contact-free defects, not by angularly almost equilateral rhombi or ears. It does NOT exclude the bulk matching, and no exact triangle in the original optimizer is proved. The unrestricted root remains open.
