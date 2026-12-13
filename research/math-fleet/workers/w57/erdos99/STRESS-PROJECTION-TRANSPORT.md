# Exact stress projection transport and contact-mass localization

Status: written mathematical lemma, not Lean-verified. Applies to original sites of any finite one-separated diameter optimizer, and to any original core for which the normalized vertexwise equilibrium stress has been established. Does not assume that the stress is positive on every contact. Does not prove the root or any upper bound on the high-denominator matching.

## Existence and normalization

Let A be a globally diameter-minimizing n-point one-separated configuration, D>1. E is its original unordered unit pairs; F its original unordered diameter pairs. For pair e=xy write l_e=|x-y|, u_e=(x-y)/l_e. For arbitrary site velocities w, put g_e(w)= (x-y) dot (w_x-w_y)/l_e^2. If min_E g_e(w)>max_F g_f(w), the finite strictly inactive constraints stay inactive for small positive t, and normalization of A+t w by its minimum distance produces a strictly smaller diameter. Thus no such w exists. The two finite convex hulls of linear functionals intersect by strict separation in finite dimensional space. Hence there exist alpha_e,beta_f >=0, with sum_E alpha=sum_F beta=1, and

    sum_E alpha_e g_e(w) = sum_F beta_f g_f(w)    (1)

for EVERY w. The following statements hold for every such stress, also for a stress on tied subsets as in the preceding second-order criterion. No transfer of triangles from a replacement configuration is involved.

## Exact directional transport

For a unit vector v write s_x=v dot x, a_e=min(s_x,s_y), b_e=max(s_x,s_y), c_e=|v dot u_e|. For any t not equal to a projected site coordinate, choose w_x=v*1_{s_x>t}. Equation (1) gives

    sum_E alpha_e c_e 1_{a_e<t<b_e}
      = (1/D) sum_F beta_f c_f 1_{a_f<t<b_f}.    (2)

Indeed a crossing pair has positive numerator |s_x-s_y| and otherwise zero. In particular every open projection slice crossed by a positively weighted diameter chord is crossed by a positively weighted unit edge (away from finitely many site coordinates). All coefficients are nonnegative.

For ANY Lebesgue measurable I subset R, integrating (2) gives

    sum_E alpha_e c_e |I intersect (a_e,b_e)|
      = (1/D) sum_F beta_f c_f |I intersect (a_f,b_f)|.   (3)

Equivalently the weighted projection measures obtained by pushing uniform arclength probability along edges forward under projection, with weights alpha_e*c_e^2 and beta_f*c_f^2 respectively, are identical. If c_e=0 the measure is zero. This is more than equality of global directional moments; all projected intervals, including arbitrarily short ones, are tested.

## Edgewise cap and spatial mass

For any particular unit pair e with positive stress, choose v=u_e and a generic t strictly between its projected endpoints. The e summand on the left of (2) is alpha_e. Consequently

    alpha_e <= (1/D) sum_F beta_f |u_e dot u_f| <= 1/D.    (4)

Let K be any nonempty compact convex set and E_K the contacts whose midpoints are in K. Define w_K(v)=max_{z in K} v dot z - min_{z in K} v dot z. All projections of endpoints of E_K are in the projection interval of K enlarged by 1/2 at either end. Applying (3) with this interval shows

    sum_{E_K} alpha_e c_e^2
       <= (w_K(v)+1)/D * sum_F beta_f c_f.              (5)

Let v rotate uniformly on the unit circle, so mean c_e^2=1/2 and mean c_e=2/pi. If K is a radius-r closed disk with ANY center o, w_K=2r, hence

    sum_{|m_e-o|<=r} alpha_e <= 4(2r+1)/(pi D).         (6)

For r=D/4 the outer stress mass is at least 1-2/pi-4/(pi D), exceeding 7/20 for D>=160. Indeed pi>3.14 and 2+4/160=2.025<0.65*3.14. This is stronger than the earlier cubic bound (D^2-4)/(13 D^2) on the same outer set. By (4) there are strictly more than 7D/20 distinct original unit edges with positive stress and midpoint outside that disk. This is a count of edges, not vertices or disjoint edges. Under triangle-freeness each vertex has at most five unit neighbors (six force successive gaps pi/3), so greedy matching of this outer graph produces strictly more than 7D/180 vertex-disjoint original unit edges (each selected edge removes at most 9). These are UNIT edges, not the nonunit arithmetic matching.

The same argument gives a disk-cover bound: if all positive-stress contact midpoints lie in a union of k disks of radii r_j, then

    sum_j (2 r_j+1) >= pi D/4.

For general K retain the integral in (5), rather than discard the directional diameter distribution. In particular for convex K of perimeter P (using the usual Cauchy projection formula, or twice segment length for a segment), mean w_K=P/pi and c_f<=1 give the alternative bound

    sum_{E_K} alpha_e <= 2(P/pi+1)/D.

These conclusions are unconditional for normalized vertexwise equilibrium stress. They do not follow merely from directional moment weights, which need not balance at vertices.

## Next obstacle

The bound forces a spatially distributed set of original unit contacts, even for stresses restricted to a second-order tie set. It can rule out a candidate tie stress localized in a union of disks of too small aggregate radius. It is only a linear-in-D contact count, not the quadratic-in-D high-denominator matching obstruction. No proof is known here that such matching confines the stress support to small disks or forces a violation of (2). In particular, a stress carried by a macroscopic boundary network can satisfy these tests while many bulk sites are slack. Root remains open. No publication to the proof catalog is justified.
