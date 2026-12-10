# Directional row-cap exchange

Written mathematics, w57 generation 3, 2026-12-10 UTC. No Lean acceptance or independent review is claimed. This strengthens COVER-SENSITIVE-EMPTY-CAPS.md without an area approximation or a phase hypothesis.

## Proposition

Let A be an original n-point planar one-separated global diameter optimizer of diameter D>0, C a vertex cover of its diameter graph, c=|C|, and P the nondegenerate convex hull of A minus C (or the original hull). Write L_i for its maximal side lengths and v_i for corresponding unit tangent vectors. Then for every unit vector u,

    sum_i sqrt((L_i^2-8D)_+) |u dot v_i| <= 2(c-1).       (1)

In particular,

    sum_i sqrt((L_i^2-8D)_+) <= pi(c-1),                   (2)
    L_i^2 <= 8D + (c-1)^2.                                (3)

The last bound improves the area-based single-side bound when c-1 is sufficiently small compared with sqrt(D). The directional bound is simultaneous and retains information about orientation. None of these bounds assumes triangle-freeness.

## Proof

Use the same compact convex diameter-D completion K containing A as in COVER-SENSITIVE-EMPTY-CAPS.md. For side i use coordinates (s,t) with side endpoints (-L_i/2,0),(L_i/2,0) and outward unit normal in the positive t direction. For 1<t<(L_i^2/4-s^2)/(2D), the prior squared-distance interpolation proof shows (s,t) lies in int K and is at distance >1 from all retained sites. This also holds when P is the original hull, which contains the retained sites.

Fix t>1. On each side take the open row segment of those eligible points at exactly height t, length a_i(t)=sqrt((L_i^2-8Dt)_+). Zero length means the row is empty. The rows lie on the boundary of the convex parallel body P+t B (B the closed unit disk): the support line in the outward normal direction has shifted by t, and the point is the corresponding original side point plus t times the normal. The rows are disjoint because nearest projection onto P is unique and lands in the relative interior of the corresponding side. They are all in int K, even if other parts of the parallel body lie outside K.

Project their union onto a line in direction u. Denote the projected set by J_t(u). It is a finite union of intervals and possibly singleton points. Its one-dimensional Lebesgue measure is at most c-1. Indeed averaging the number of points of x+Z in J over x in [0,1) gives |J|. If |J|>c-1, some translate yields at least c distinct projected coordinates, and selecting one eligible row point over each gives c one-separated replacements (distance is at least the difference of their projections). Every retained-retained distance is strictly below D since C is a vertex cover; all replacement-retained and replacement-replacement distances are strictly below D since each replacement is in int K. This contradicts global optimality of the original n-point set, after selecting exactly n points and rescaling if necessary. No claim that such a replacement preserves the original exact unit graph is needed.

For almost every projected coordinate (discard the two extreme coordinates and the finitely many projections of rows parallel to the projection fibers), the line perpendicular to u intersects the boundary of P+t B in at most two points. This follows because the intersection with the convex body is an interval, and a line at a strictly interior projection coordinate meets its interior, so only its endpoints can be boundary points. Thus the sum of projected row lengths is at most 2|J|, by integrating interval multiplicities. A row perpendicular to u contributes zero length and does not affect this estimate. Consequently sum_i a_i(t)|u dot v_i|<=2(c-1). Let t decrease to 1, using continuity of each finite summand, to obtain (1).

Average (1) over u on the unit circle. The mean of |u dot v_i| is 2/pi for each fixed unit tangent. This proves (2). For a single row choose u=v_i: its projection alone has length a_i(t), hence a_i(t)<=c-1 by the stronger |J| bound. Let t decrease to 1 to obtain (3). The use of open rows ensures strict separation from retained sites and strict subdiametral distances; distances between row points can equal one, which is allowed.

## Combining with the existing area cap estimate

With b_i=sqrt((L_i^2-8D)_+), the two simultaneous necessary budgets are

    sum b_i <= pi(c-1),
    sum b_i^3 <= 6 sqrt(3) D(c-1).

In particular the number of sides with L_i^2>=8D+s^2 for any s>0 is at most

    (c-1) min(pi/s, 6 sqrt(3) D/s^3).

Also (1) rules out a candidate cover if its long retained sides are aligned sufficiently well in any fixed projection direction, independently of the integrated area of the caps. These are actual fixed-cardinality strict exchange tests, not an inference of exact equality from near-unit triangles.

## Remaining gap

A regular dense boundary shell can have all L_i below sqrt(8D), in which case every row and area term vanishes. Nothing here forces a triangle-free original optimizer to violate either cap budget. The unrestricted conjecture and the original positive-density nonunit matching obstruction remain open.
