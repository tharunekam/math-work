# Global lattice replacement of rhombic patches

2026-12-08 UTC. w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. Inputs: MINIMAL-CORE-PARALLEL-CUTS.md, RHOMBUS-TRACK-DEFECTS.md, PINNED-CONTACT-STRESS-AND-BENDING.md. Here A is the ORIGINAL globally diameter-minimizing one-separated n-site set, triangle-free, of diameter D>1. H is a minimum hereditary local core at its original coordinates. No assumption that H is globally optimal at cardinality h=|H| is used. Denote the planar connected unit-contact graph of H by G; its unit edges are noncrossing. Write t for the number of diameter endpoints of H, m for the number of its edges, b for the length of its outer face walk (bridge incidences counted twice), and e for the sum of length(F)-4 over bounded faces of G. Every bounded face has length at least four, and a bounded face of length four is a simple unit rhombus: a bounded face has a cycle on its boundary and a length-four walk containing a cycle in a simple triangle-free graph must itself be a four-cycle. All other bounded faces have length at least five. Let r be the number of rhombic bounded faces.

## 1. Linear defect perimeter from pinned rigidity

Euler and face incidence counting give

    m = 2h - 2 - (b+e)/2.

If h>t, the pinned sparsity theorem of PINNED-CONTACT-STRESS-AND-BENDING applied to all nonterminals gives at least 2(h-t)+1 unit edges incident to nonterminals, so m>=2(h-t)+1. If h=t, the same inequality m>=1 holds by connectedness and D>1. Consequently

    b+e <= 4t-6.

When h>t the strengthened inequality b+e+2m_TT<=4t-6 also holds, where m_TT is the number of terminal-terminal unit edges. The combined length P_def of outer and nonrhombic bounded face walks satisfies

    P_def = b + sum_{nonrhombic F} length(F) <= b+5e <= 20t-30,

since k<=5(k-4) for each integer k>=5. The number f of nonrhombic bounded faces is at most e. As r=m-h+1-f, we have

    h-r = 1 + (b+e)/2 + f <= 1+3(b+e)/2 <= 6t-8.

Every terminal of H is a uniquely exposed hull vertex: a diameter partner y of x gives (z-x) dot (y-x)>=|z-x|^2/2 for every z in H. Consecutive terminal sites have distance at least one, and the perimeter of their convex polygon is bounded by twice the sum of its coordinate widths, at most 4D. The two-terminal case is immediate. Thus t<=4D. The same terminal count applies separately to A.

These bounds do not assume the outer walk is a simple polygon or that all hull sides are unit edges. In particular the full nonrhombic/exterior boundary length is O(D) even for a core with holes.

## 2. A global patch exchange inequality with a diameter-cover budget

This is independent of hereditary minimality. Suppose R is the union of the closed rhombi of ANY selected family of bounded rhombic faces of G. Write a(R) for its Euclidean area and V_R for the set of their distinct corner sites. Every point of A in R belongs to V_R (the rhombus exclusion argument in RHOMBUS-TRACK-DEFECTS: for a point in a unit rhombus, independent barycentric Bernoulli choices give a corner with squared distance <=1/2). Let X=A minus V_R, and let tau be the minimum size of a vertex cover of the graph on X whose edges are the original distance-D pairs. Thus tau<=4D by the terminal count on A; tau can be zero. Let P_R count the distinct unit edges on the boundary of R. The boundary is a subset of the union of these edges: any edge incident to two selected faces has a neighborhood in R away from its endpoints, and any boundary vertex of the polygon union is incident to a boundary edge. In particular when all rhombic faces are selected, P_R<=P_def because each boundary edge has an unselected face on its other side (including the exterior).

Define the measurable eroded patch

    R_1 = {p in int(R) : dist(p, boundary(R)) >= 1}.

For empty R take R_1 empty. The area lost is at most (2+pi)P_R: each unit segment's closed one-neighborhood is a capsule of area 2+pi, and their union covers all removed points up to a null set. Thus a(R_1)>=a(R)-(2+pi)P_R. Every point of R_1 is at least one away from every site of X, because X is outside R and the segment to such a site must cross the boundary. Each point of R_1 is also in the interior of conv(A): R lies in conv(H) and a neighborhood in R is a neighborhood in conv(A). An interior point of this convex hull has distance strictly less than D from every point of the hull, since otherwise a short displacement away from that point would contradict diam(conv(A))=D.

Let rho=2/sqrt(3), the density of a triangular lattice of unit spacing. Translate this lattice over a fundamental parallelogram. The expected number of its sites in R_1 is exactly rho*a(R_1), by partition of the plane into translated fundamental domains and integration of the indicator of R_1. Some translation has at least the ceiling of this expectation (the count is integer and bounded). Its sites are one-separated and separated from X. Delete a diameter vertex cover of size tau from X. Every remaining old-old distance is strictly less than D, and all distances involving new sites are strictly less than D by the interior argument.

If the translated lattice had at least |V_R|+tau points in R_1, the resulting packing would contain at least n points of diameter STRICTLY LESS than D. Select any n; if its achieved minimum distance is greater than one, rescale downward by the reciprocal of that minimum. The result has exactly n points and achieved minimum distance one, contradicting the ORIGINAL global optimizer hypothesis. Therefore every translated lattice count is at most |V_R|+tau-1. Taking the expectation yields the exact necessary inequality

    rho*a(R) <= |V_R| + tau - 1 + rho*(2+pi)*P_R.       (1)

The argument is also valid when R is empty (then tau>=1 since X=A). The same proof works if a larger set of original vertices is removed: use its cardinality in place of |V_R| and take the diameter cover of the residual original sites. This is a genuine same-cardinality global comparison, not a claim that the replacement is another minimizer or that it forces an exact triangle in A.

## 3. A linear total angular excess bound for ALL rhombi of the original core

Apply the replacement with R the union of all rhombic bounded faces, removing ALL h sites of H. Let tau_0 be the minimum diameter vertex cover of A minus H, so tau_0<=4D. The acute angle theta_F of each unit rhombus satisfies pi/3<theta_F<=pi/2, because the short diagonal is strictly longer than one in the triangle-free original configuration. Its area is sin(theta_F), and interiors of the faces are disjoint. Formula (1), with h and tau_0 substituted, gives

    sum_F (sin(theta_F)-sqrt(3)/2)
      <= (sqrt(3)/2)*(h-r+tau_0-1) + (2+pi)*P_R
      <= (sqrt(3)/2)*(6t-9+tau_0) + (2+pi)*(20t-30)
      <= C D,

where one may take C=14*sqrt(3)+80*(2+pi), since t,tau_0<=4D. This bound is uniform over all original triangle-free global optimizers. It is valid even when the core occupies only part of the convex hull and the other original points are entirely arbitrary outside the rhombi.

By concavity of sin on [pi/3,pi/2], the chord slope c0=(1-sqrt(3)/2)/(pi/6)>0 gives sin(theta)-sqrt(3)/2 >= c0*(theta-pi/3). Consequently

    sum_F (theta_F-pi/3) <= (C/c0) D.                   (2)

For every fixed delta>0, at most (C/c0)D/delta rhombi have acute angle >=pi/3+delta. Also r>=h-6t+8>=h-24D+8. If a hypothetical sequence has h/D tending to infinity, almost all its rhombi have angles tending to 60 degrees in the precise counting sense of (2). If h is of quadratic order in D, their average angular excess is O(1/D). This improves the prior localization dichotomy by imposing a linear global angular-defect budget on the whole rhombic portion, irrespective of occupancy of the holes. It uses the true fixed-cardinality optimum through deletion of a residual diameter vertex cover after the lattice replacement.

## 4. Scope and next obligation

These arguments leave open the possibility h=O(D), or of a quadratically large rhombic core with positive but O(1/D) mean angle excess. They do not yield a strictly positive uniform lower bound on each nonzero excess. The >n/19 original nonunit matching is NOT excluded; it need not be supported on H. A successful next step would derive a sublinear boundary/diameter-cover replacement cost, a positive angle gap on sufficiently many rhombi from the active constraints, or a compatible deformation exploiting the total angular excess. No unrestricted root solution, Lean build, or upstream submission claimed.
