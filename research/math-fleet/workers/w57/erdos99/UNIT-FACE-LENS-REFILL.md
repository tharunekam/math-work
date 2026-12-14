# Refilling convex unit faces using vertex exclusion and lens credits

2026-12-14; w57 generation-5 supporting work, written mathematics only. Inputs: CANONICAL-SKELETON-CONVEX-POCKETS.md (8d2db383f8aa14e1e7e5c1358b1b68d331a94e49) and its AGGREGATE note (5b465a002e94bac1114d392579cb6f41060ecb3b). Let A be an original triangle-free globally diameter-minimal one-separated configuration, D>1. Retain the preceding skeleton hypotheses, especially that every old bounded unit-contact face F is a strictly convex simple polygon. This note does not require the added hull pockets to have unit bases. No claim of an exact original triangle or a new kernel-verified geometric theorem.

## 1. Replace one-erosion by actual vertex exclusion

For an old bounded face F with vertices p_1,...,p_l and unit sides, let
    V_F = {x in int(F): |x-p_i|>1 for every i}.
No extra distance-one restriction from the sides is needed.

Segment clearance: if both endpoints of a unit segment are at distance >=1 from q, then dist(q,segment)>=sqrt(3)/2. If the closest point is an endpoint this is immediate; otherwise use the closer endpoint, whose tangential offset is <=1/2, and Pythagoras. Strict endpoint inequalities imply strict clearance. Thus each new point in V_F is >sqrt(3)/2 from every side of F. Every original point not a vertex of F is >=sqrt(3)/2 from every side of F.

A segment from x in V_F to a point outside the closed face crosses a side of F (possibly at a vertex). For an original outside point q not a face vertex the length of this segment is >sqrt(3), by adding the two endpoint distances to the crossed side. If q is a face vertex then |x-q|>1 by definition. In particular x has strict separation from all original skeleton vertices, not just the vertices of F. If two new points are in distinct old bounded faces, each has strict clearance from all skeleton vertices by this argument, so the same crossed-side argument applies to their mutual distance. Original mobile points inside a refilled face are deleted. Consequently arbitrary independent lattice translations in V_F for different selected old bounded faces are compatible, with no side erosion and without moving any skeleton sites or exterior mobile sites.

Write m_F for the original mobile population of F, rho=2/sqrt(3), and tau for the original full diameter-graph vertex cover number. Lattice translation averaging gives at least ceil(rho*area(V_F)) new sites in each selected face. All are strictly interior to conv(A), hence all their distances to conv(A) are strictly less than D. As in the earlier refill argument, delete a diameter vertex cover if the simultaneous gain is >=tau. Therefore
    sum_F max(0, ceil(rho*area(V_F))-m_F) <= tau-1.
This is an actual global-optimality restriction; it also allows mixtures with one-eroded added-hull pockets (insertions there have clearance >1 from their boundaries, and original sites on the selected pocket bases are removed). The same original outside-point and crossed-side arguments prove compatibility in either order. Competitors need not be triangle-free.

## 2. Lens credits for long unit faces

For any such face with l>=7 let a=area(F) and theta_i its interior angles. One-separation of the two neighboring vertices at distance one from p_i gives theta_i>=pi/3; equality would make an original unit triangle, hence theta_i>pi/3. Each theta_i<pi. At most three are acute, since their exterior turns exceed pi/2 and sum of all exterior turns is 2pi.

Let B_i be the closed unit disk centered at p_i, restricted to F. Its area is at most theta_i/2 (the sector of angle theta_i). The half-lens L_i of the two unit disks at the ends of side p_i p_(i+1) on the inward side has area J=pi/3-sqrt(3)/4. It lies in the closed disk of radius sqrt(3)/2 centered at the side midpoint, since the average of its two squared endpoint distances equals squared distance to the midpoint plus 1/4.

Every nonincident unit side is at distance >=sqrt(3)/2 from this side: for disjoint planar segments a minimum distance is realized at an endpoint of at least one segment (parallel overlapping projections also have such a minimizer), and the segment clearance lemma applies to that endpoint. The boundary of the midpoint disk has area zero. Thus, up to null sets, the part of the half-lens satisfying both incident neighboring side halfplanes lies inside F: follow the straight line from the midpoint to the point; an exit via a nonincident side is impossible, and an exit via an adjacent side is excluded by its halfplane. This argument avoids assuming that the full half-lens lies in every convex unit face.

The half-lens at either endpoint has polar angular range [0,pi/2] relative to the side ray, with radial bound min(1,2 cos(phi)). Clipping by an adjacent angle theta<pi/2 removes area at most
    integral_theta^(pi/2) 2 cos(phi)^2 dphi
    <= pi/6-sqrt(3)/4 = K,
because theta>pi/3; for theta>=pi/2 it removes none. Each acute vertex contributes to at most two lens losses, and there are at most three. Hence
    sum_i area(B_i intersect B_(i+1)) >= l J - 6K.

For x in int(F), not all l unit disks can contain x. Indeed if all did, each pair of radial vectors for consecutive vertices in angular order would form an angle >=pi/3: for 0<r,s<=1, an angle <pi/3 implies r^2+s^2-2rs cos(angle)<1 (maximize on the square [0,1]^2, with equality at a zero radius endpoint only). With l>=7 the angular gaps cannot sum to 2pi. The nonempty subset of cyclic vertex labels whose disks contain x is therefore a proper subset. The induced subgraph of the cycle on this subset is a forest, so the number of included vertices minus included cyclic adjacencies is at least one. Pointwise integration gives
    area(union B_i) <= sum_i area(B_i) - sum_i area(B_i intersect B_(i+1))
                  <= (pi/2)(l-2) - l J + 6K
                   = (pi/6+sqrt(3)/4) l - 3sqrt(3)/2.
Boundary points have zero area. Taking complement proves the improved refill-area bound
    area(V_F) >= max(0, a - (pi/6+sqrt(3)/4) l + 3sqrt(3)/2).

Compared to the earlier a-l erosion lower bound, the untruncated right side improves by (1-pi/6-sqrt(3)/4)l+3sqrt(3)/2, with a positive linear coefficient about 0.0433885. The improvement is strict wherever the old lower bound is positive. This is a bound for all original long unit faces, with no assumption of a regular face, and is not an equality formula for V_F.

## 3. Aggregate consequence

For any collection J of old bounded faces with l_F>=7,
    sum_(F in J) m_F >= rho [sum a_F - (pi/6+sqrt(3)/4)sum l_F
                            + (3sqrt(3)/2)|J|] - tau + 1.
Equivalently the coefficient of |J| after multiplying by rho is exactly 3. The sum of positive integer gains in section 1 is stronger and can be used even when individual area lower bounds are negative. Short faces and nonunit-base pockets retain their previous bounds.

This improvement reduces the loss per contact side and explicitly rewards the number of long faces. It does not yet overcome tau unconditionally; in particular the bulk matching can be supported on skeleton sites or on dense mobile populations. The root is open. Independent review and formal geometry remain outstanding.
