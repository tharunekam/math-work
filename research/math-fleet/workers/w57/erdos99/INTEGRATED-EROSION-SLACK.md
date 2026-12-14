# Inner-parallel face erosion gives a quantitative boundary-buffer charge

2026-12-14. Independent written lemma using Oler's inequality and elementary convex geometry. Under the integrated regular-hull hypotheses of INTEGRATED-OLER-DEFICIT.md, the global slack sum is at most r+1. The individual face argument below applies to ANY strictly convex unit-sided bounded contact face F of a one-separated original configuration, without integration or optimality. Write a=area(F), P(0)=2k for its perimeter (in this note an even face), m for its original interior population, rho=2/sqrt(3), and delta=rho*a-(m+k-1). By Oler delta>=0. Put h=sqrt(3)/2=1/rho.

## 1. Exact erosion identity and nonnegative trapezoid penalty

Write F_t={x in F: dist(x,boundary F)>=t} and P(t)=perimeter(F_t), for 0<=t<=the inradius. For the degenerate terminal set use the continuous convex-body perimeter (twice segment length for a segment, zero for a point). For every unit side, one-separation from its endpoints gives distance at least h to the segment. Therefore every interior site is in F_h. In the triangle-free case its distance to the boundary is strictly greater than h: if a closest boundary point is a vertex, its distance is >=1; otherwise equality h forces the site at a perpendicular height h above the midpoint of a unit side and at unit distance from both endpoints, an exact unit triangle. The distance to the boundary equals the minimum distance to the finitely many segments.

For a convex polygon the erosion is the intersection of its supporting halfplanes shifted inward by t. This gives the Minkowski inclusion
    (1-u)F_s+u F_t subset F_((1-u)s+u t).
Cauchy's perimeter formula (perimeter is the integral of directional widths over a half-circle) implies both monotonicity and Minkowski additivity. Hence P(t) is nonincreasing and concave on the erosion interval, including its terminal limit. The area loss is
    area(F)-area(F_c)=integral_0^c P(t) dt.
For polygons this follows by differentiating the area as the finitely many active supporting lines move inward at unit speed, away from the finitely many combinatorial breakpoints; alternatively the distance-to-boundary coarea formula gives the same identity. Concavity and rho*h=1 give the nonnegative trapezoid penalty
    E_F=rho*integral_0^h P(t)dt-(P(0)+P(h))/2 >=0
when the inradius is >=h. If P is strictly above its chord somewhere in [0,h], E_F>0. Thus a change of nonzero slope in the inner-perimeter profile in the open interval gives a strictly positive charge even before counting deeper buffers.

## 2. A lower bound on original sites in the boundary layer

For h<=c<=inradius, let m_c count original interior sites with boundary distance >=c. Applying Oler to F_c gives m_c<=rho*area(F_c)+P(c)/2+1 (by limits in the terminal degenerate case). Subtracting this bound from m=rho*a-k+1-delta gives
    m-m_c >= E_F + rho*integral_h^c P(t)dt +(P(h)-P(c))/2 -delta
          >= E_F + rho*(c-h)*P(c) +(P(h)-P(c))/2 -delta.
This is a lower bound on the number of ORIGINAL interior sites with boundary distance <c. No perturbation or replacement of those sites occurs.

For a collection of such faces in the integrated regular-hull model, summing and using sum delta<=r+1 yields
    sum (m_F-m_F,c) >= sum [E_F+rho*(c-h)*P_F(c)+(P_F(h)-P_F(c))/2] -(r+1).
Different c_F can also be used in different faces. This quantifies an obstruction to simultaneously empty boundary buffers.

## 3. Weighted clearance budget

Suppose m>=1 and every interior site has distance >=c=h+eta from the boundary. Then m_c=m and
    delta >= E_F+rho*eta*P(c)+(P(h)-P(c))/2.
In particular delta>=rho*eta*P(c). The disjoint radius-1/2 disks of the m original interior sites lie inside F_c+B_(1/2), whose area by Steiner and the isoperimetric inequality is <= (P(c)+pi)^2/(4pi). Thus m*pi/4 <= (P(c)+pi)^2/(4pi), so P(c)>=pi*(sqrt(m)-1). This remains valid by continuity for a segment or point at the terminal erosion. It follows that
    delta >= rho*pi*eta*(sqrt(m)-1).
In a triangle-free configuration the minimum clearance surplus eta_F=min_{original interior x} dist(x,boundary F)-h is strictly positive for each occupied face, but need not have any uniform positive lower bound. The integrated regular-hull slack bound implies the weighted sum
    sum_{occupied F} eta_F*(sqrt(m_F)-1) <= (r+1)/(rho*pi).
More generally if all original interior sites of a given face have pairwise distances >=1+epsilon to its boundary vertices, the segment estimate strengthens to c>=sqrt((1+epsilon)^2-1/4)>=h+epsilon (for 0<=epsilon; endpoint distances also dominate this value). Thus the same bound holds with epsilon replacing eta_F.

These estimates distinguish coherent small dilation from fixed-size boundary buffers. In particular the old global slack budget controls a weighted empty boundary layer, not just the number of defective faces. It cannot by itself exclude gaps tending to zero with D, and does not convert the verified high-denominator near edges into exact unit edges. The unrestricted root remains open. No independent review or Lean replay of this geometry is claimed.