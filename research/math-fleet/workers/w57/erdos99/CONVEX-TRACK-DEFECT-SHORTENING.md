# Convex-hull successful tracks: a defect-perimeter lower bound and strict shortening

2026-12-13 UTC; support for w57-erdos99-20261205. Written mathematics; not Lean-verified or independently reviewed. This extends RHOMBUS-TRACK-DEFECTS.md from a core with no collinear hull sites to the entire original one-separated configuration, with arbitrary collinear boundary sites and arbitrary missing hull contacts. It gives an actual fixed-cardinality shortening test, not a replacement claiming to prove a triangle in the old configuration.

## 1. Track inventory, allowing collinear hull sites

Let A be a finite one-separated planar set with no unit equilateral triangle and nondegenerate convex hull K, diameter D, perimeter P. Draw its entire unit-contact graph; connectedness is unnecessary. Edges do not cross (RHOMBUS-TRACK-DEFECTS.md). Call a face rhombic only if its closure is a simple unit rhombus with no extra graph in its interior. Subdivide the boundary of K at all original boundary sites, and let B count the unit boundary segments. They are precisely the contact edges along the boundary. Put U=P-B, the total length of all other subdivided hull segments. Let F be the number of edge-side incidences of nonrhombic faces, INCLUDING the exterior, excluding the outward incidence of every unit hull edge. Count both sides of bridges distinctly. Isolated vertices introduce no edge incidences.

From each of the B unit boundary edges start the inward track, proceeding across rhombic faces by joining midpoints of opposite parallel sides. As in RHOMBUS-TRACK-DEFECTS.md, the normal coordinate in the inward normal direction increases strictly along every step. A track therefore terminates in a nonrhombic incidence, possibly with zero steps. Call it successful if that final incidence is the outward incidence of another unit hull edge. All other initial edges have distinct terminal incidences counted in F, since the deterministic track rule reverses uniquely. This remains true at bridges or an exterior incidence with zero steps. Let S count successful initial edges; then B-S <= F.

Reversal pairs successful edges, whose supporting lines of K are parallel and opposite by strict normal progress. The interior of a successful track is in int(K): a rhombus midpoint link is inside its face except for its endpoints, and the first exit through another hull edge terminates the track. Tracks of distinct unoriented directions have alternating endpoints on the convex boundary (even with collinear intermediate sites), so they intersect. A crossing must be at the center of a common rhombus, traversing its two different pairs of opposite sides. The angle between their directions on the unoriented circle exceeds pi/3: otherwise the rhombus short diagonal has length <=1, contradicting separation or triangle-freeness. Hence at most TWO unoriented directions can have successful tracks. For each direction there are at most two maximal straight hull sides on its opposite support lines, but there may now be many successful unit edges on each such side. In particular S is at most the total length of four maximal straight hull sides.

The proof concerns actual original contact edges, not snapped near edges.

## 2. Minkowski decomposition by successful edge vectors

Orient the subdivided polygon boundary counterclockwise. For each successful direction, exactly as many successful oriented edges have direction +u as -u, by track reversal. Consequently the successful edge vectors, in their cyclic boundary order, are the edges (with subdivisions allowed) of a parallelogram Q, possibly a segment or point. Write Q, up to translation, as [0,a]+[0,b], taking a or b zero when necessary. The complementary oriented edge vectors also sum to zero and form a convex polygon R, possibly degenerate. The cyclic merging rule for edge vectors of convex polygons gives K=Q+R up to translation. One elementary justification is to traverse supporting faces as the outward normal turns: the exposed face of a Minkowski sum is the sum of the exposed faces, so edges in one direction add their vectors and all other directions are retained. This includes segments by counting their two opposite traversals.

Thus P(R)=P-S=U+(B-S)<=U+F, where a segment has perimeter twice its length and a point has perimeter zero. Also diam Q<=D since a translate of Q lies in Q+R. If Q is a parallelogram, its area is half the absolute determinant of its two diagonals, hence <=D^2/2. The degenerate case satisfies the same inequality.

For a compact convex polygon C, adding a segment [0,a] increases area by |a| times the width of C perpendicular to a, by integrating parallel slices. Applying this first for a and then b gives
    area(K)=area(R)+area(Q)+|a| width_R(n_a)+|b| width_R(n_b)
with zero terms omitted. The width of R in a unit direction n is half the total variation of the projection of its cyclic boundary, i.e. (1/2) sum_f |n dot f| over its oriented edge vectors f. This is valid also for a segment traversed twice. The last two terms in the area formula sum to (1/2) sum_f (|det(a,f)|+|det(b,f)|). Since |a+b| and |a-b| are both <=D, for any unit n,
    |n dot a|+|n dot b|=max(|n dot (a+b)|,|n dot (a-b)|)<=D.
It follows from the planar isoperimetric inequality for R (trivial in degenerate cases) that, putting L=F+U,
    area(K) <= D^2/2 + D L/2 + L^2/(4 pi).                  (1)
This is not an assumption that the whole set is supported on a rhombic lattice.

## 3. Explicit strict-shortening theorem

For ANY such one-separated triangle-free configuration with D>=100 and L<=D/4, (1) and Oler's packing inequality imply
    n <= (2/sqrt(3)) (5/8 + 1/(64 pi)) D^2 + pi D/2 + 1.
Here P<=pi D by the perimeter-width formula. The packing inequality is Oler's theorem as stated in Folkman and Graham, Canad. Math. Bull. 12 (1969), 745, https://doi.org/10.4153/CMB-1969-096-7 .

A triangular lattice of unit spacing translated uniformly over its fundamental domain has mean population (2/sqrt(3)) pi d^2/4 in the closed disk of diameter d. Take d=23D/25. The difference between this mean and the preceding upper bound for n is strictly greater than D^2/30-pi D/2-1>0. Indeed pi>157/50 and 1/(64 pi)<1/192 imply pi*529/2500 - 5/8 - 1/(64 pi)>1/30, and 2/sqrt(3)>1. For D>=100, the last displayed strict inequality follows from pi<22/7.

Some translation of the lattice disk therefore contains at least n sites. Select any n, and if their attained minimum distance is >1 normalize it downward to 1. This produces an exact n-site configuration with minimum distance one and diameter at most 23D/25, strictly smaller than D. Thus no original global optimizer satisfying the hypotheses can have F+U<=D/4. No replacement argument infers a triangle in the old sites.

## 4. Much stronger asymptotic defect constraint on every original optimizer

Now assume A is an ORIGINAL global diameter optimizer. By the strict disk-averaging competitor, n>=kappa D^2+1, kappa=pi/(2 sqrt(3)): for every d<D no translated unit triangular lattice disk can contain n points, so its mean is <=n-1; let d increase to D. Together with Oler and P<=pi D this gives
    0 <= Delta=pi D^2/4-area(K) <= pi sqrt(3) D/4.
The planar isoperimetric inequality gives P>=pi D sqrt(1-sqrt(3)/D)>=pi D-pi sqrt(3) for D>=sqrt(3).

Let ell be the length of any maximal straight hull side. The difference body C=K-K lies in the disk of radius D about the origin and has area >=4 area(K) by Brunn-Minkowski. The exposed face of C in the side's outward normal direction is the difference of the two corresponding opposite support faces of K. It has length at least ell. Its support line has distance h>=0 from the origin and the disk chord there has length >=ell, so h<=sqrt(D^2-ell^2/4) and D-h>=ell^2/(8D). The disk cap beyond this line has area >=(2/3) ell (D-h)>=ell^3/(12D): at height x=h+t(D-h), 0<=t<=1, the chord length is at least ell sqrt(1-t), since D+x>=D+h. The opposite cap is disjoint up to a null set and equally missing from C by central symmetry. Therefore
    4 area(K) <= area(C) <= pi D^2 - ell^3/(6D),
    ell^3 <= 24 D Delta <= 6 pi sqrt(3) D^2.
This gives a direct bound for collinear hull runs on every original optimizer; no closeness of the optimizer to a particular translated disk is assumed.

The at most four successful support sides from Section 1 yield
    S <= 4 (6 pi sqrt(3))^(1/3) D^(2/3).
Since F+U>=P-S,
    F+U >= pi D - pi sqrt(3) - 4 (6 pi sqrt(3))^(1/3) D^(2/3). (2)

Thus a hypothetical original triangle-free optimizer has essentially its entire convex perimeter charged to noncontact hull length or unsuccessful-track defect incidences. When every hull segment is unit, the bound charges the nonrhombic/exterior incidences alone; when hull contacts are rare, the noncontact length may absorb the bound.

## 5. Scope and unresolved obligation

The new geometric hypothesis in the strict test is SMALL F+U, not small total number of nonunit edges. The prior hereditary core estimate bounds a different defect inventory, only O(D) with a large constant; it does not give F+U<=D/4 on the entire original hull. Formula (2) is necessary, not contradictory to existing upper bounds. A future step needs an upper defect-perimeter estimate smaller than pi D, or a nonlocal exchange exploiting the forced failed tracks. No unrestricted root proof, new native Lean acceptance, independent reviewer, or upstream submission is claimed.
