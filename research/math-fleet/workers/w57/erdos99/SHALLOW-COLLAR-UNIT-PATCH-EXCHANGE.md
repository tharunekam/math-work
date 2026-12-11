# Shallow-collar exact global replacement of original unit-face patches

2026-12-11 UTC; w57 generation 3. Written mathematics, not independently reviewed or Lean-verified. Inputs: RHOMBIC-AREA-EXCHANGE.md, FACE-LATTICE-DISCREPANCY-EXCHANGE.md, SINGLE-CAGE-MACROSCOPIC-GRID-PATCH.md at 46679ee25ffd6734dd9ee0b2c54c3b2dcfa2f88a. The improvement is to the boundary erosion cost of an actual original-site replacement, not to a replacement minimizer's contact graph.

## 1. A sharp universal clearance from original unit edges

Let A be finite and one-separated, and let a,b be original sites with |a-b|=1. If x is any other original site and y=(1-t)a+tb, 0<=t<=1, then
    |x-y|^2 = (1-t)|x-a|^2+t|x-b|^2-t(1-t) >= 3/4.
Equality requires t=1/2 and both squared distances to a,b equal to one. Thus in a triangle-free original A the inequality is strict uniformly over the finitely many x and unit edges. No lower bound on the strict gap independent of A is asserted.

Let R be a nonempty union of closures of selected bounded faces of a straight planar unit-contact graph on a subset of A. Assume these faces are polygonal regions with positive area and boundary contained in graph edges; in particular any family of simple rhombic or convex cage faces qualifies. Let P be the number of distinct unit segments in the boundary of R, and delete precisely S=A intersect R. For every x in A minus S and p in int R, the segment xp meets the boundary at some y between them. The boundary is a union of original unit segments, so
    |x-p|=|x-y|+|y-p| >= sqrt(3)/2+dist(p,boundary R).
Consequently, writing r=1-sqrt(3)/2, all points in the eroded region V={p in int R: dist(p,boundary R)>=r} are separated by at least one from ALL surviving old sites. This is valid for disconnected and nonconvex R, and for holes. In a triangle-free A, if there are any surviving sites, the same holds for some r'<r, r'>0, depending on the actual finite configuration, by taking the minimum distance from a survivor to the finite union of closed boundary segments. If there are no survivors, any positive r'<r works. This sharpening is entirely original-coordinate; it does not assert a quantitative minimum positive gap.

## 2. One-sided collar estimate

The inner area loss is at most C P where C=r+pi*r^2. Indeed for each boundary segment the open interior of R locally lies on exactly one side at every relative interior point (the segment is an edge of the planar embedding separating selected from unselected faces). Each p in int R at distance <r from the boundary has a closest boundary point y. If y is in the relative interior of a segment, p-y is perpendicular to it and p is on the inward side: otherwise the segment from y to p would start outside R and cross the boundary again closer to p. Thus p belongs to its inward rectangular strip of width r and length one. If y is an endpoint, p is in its radius-r disk. At a boundary vertex there are at least two incident distinct boundary segments: among the cyclic face sectors the selected/unselected status changes an even, positive number of times. Hence the number of boundary vertices is <=P by summing degrees. The strips and vertex disks cover the lost area, and summing their areas proves
    area(V) >= area(R) - (r+pi*r^2)P.
The same proof works with r'. For a convex polygon R there is the sharper loss <=rP: represent R as intersection of the inward edge half-planes. For an interior point the distance to the complement is the minimum of its distances to these supporting lines. If the minimum is attained at side i, the perpendicular projection onto its line lies on that side, since the closed disk of the minimum radius centered at p lies in all half-planes and touches that line at the projection. Thus no endpoint disks are needed in the collar cover. These inequalities require no differentiability and no convexity for the first bound.

## 3. True fixed-cardinality diameter comparison

Suppose A is a global optimizer for n=|A|, with diameter D>1. Let tau be the minimum vertex-cover cardinality of the original diameter graph on A minus S. Every point in V lies in the interior of conv(A), because R is contained in that convex hull. Therefore all distances involving a point of V and any point of conv(A) are strictly <D. If V contained |S|+tau one-separated points, remove S and a diameter cover of the survivors, and insert those points. This would give n one-separated points of strictly smaller diameter, rescaling down if the achieved minimum distance were larger than one. Contradiction. It follows that the packing number of V is <=|S|+tau-1. By averaging a translated triangular lattice of covolume delta=sqrt(3)/2,
    area(R) <= delta*(|S|+tau-1) + C P.              (1)
For a convex patch replace C by r. If V has positive area, its boundary is contained in finitely many lines and circles (parallel offsets of the unit edges and circles around boundary vertices, together with original polygon edges if necessary). The strict averaging lemma in FACE-LATTICE-DISCREPANCY-EXCHANGE.md then gives strict inequality in (1). In a triangle-free A inequality (1) is already strict by using r'<r in the collar bound and P>0, without needing strict averaging.

Numerically r<0.134 and C<0.191, compared with the previous capsule coefficient 2+pi>5.14 in RHOMBIC-AREA-EXCHANGE.md. Thus the uniform coefficient on the actual perimeter cost is reduced by more than 96 percent. The cardinality and diameter-cover costs remain exactly as before.

## 4. Two applications

For any rectangular m by k original rhombic patch of the kind extracted in SINGLE-CAGE-MACROSCOPIC-GRID-PATCH.md, the old sites in R are exactly its (m+1)(k+1) vertices, by empty-rhombus geometry. Its boundary length is 2(m+k). Write e_ij for the acute angle minus pi/3. Then (1) implies
    sum_ij (sin(pi/3+e_ij)-delta)
        < delta*(m+k+tau)+2 C*(m+k)
        < 1.249*(m+k)+delta*tau.                    (2)
Here delta+2C<1.249 (e.g. delta<0.867 and C<0.191). If the patch is convex the coefficient improves to delta+2r=2-delta<1.134. With c0=(1-delta)/(pi/6)>0, concavity yields c0 sum e_ij bounded by the same expressions. This is a new quantitative necessary inequality on the macroscopic patch's actual total angular excess, obtained without moving any surviving coordinates. It is not sufficient when all positive e_ij are arbitrarily small.

For the union of ALL bounded rhombi in the minimal full-cardinality core, write h for its site count, R4 for its rhombus count, b for exterior walk length, E for bounded-face excess, f for nonrhombic bounded faces, and P_def=b+4f+E. Then |S|<=h, P<=P_def and Euler gives h-R4=1+(b+E)/2+f. Thus, if R4>0,
    sum_F (sin(pi/3+e_F)-delta)
       < delta*((b+E)/2+f+tau) + C*(b+4f+E).       (3)
This substitutes the sharpened boundary coefficient into the exact global angular-defect budget, and retains the actual bounded face count rather than bounding it by E. It is compatible with the newer full-cardinality harmonic core and dual-track face bounds, whenever those written inputs are applied. No assertion that H minimizes diameter at its own cardinality is needed. In the empty rhombus case the angular sum is zero.

## 5. Limitations

All statements above are ordinary mathematical proofs, not kernel acceptance. The replacement would imply a strict same-cardinality diameter improvement only if the inequalities are violated. They permit mean angular excess tending to zero, even for macroscopic grids, and do not exclude the off-core matching alternative or imply an exact original unit triangle. The unrestricted target remains open. No publication-ready proof is asserted.
