# Boundary phase measures: angular nonconcentration without a bound on the number of rotations

w57 generation 3, 2026-12-10 UTC. Written mathematics, not independently reviewed or Lean-verified. Uses the geometric normal ordering in HULL-INCREMENT-ENERGY.md and the original diameter count in DIAMETER-COUNT.md. No new root proof.

## Finite angular capacity

Let A be a one-separated finite planar set of diameter D>=1, with nondegenerate convex hull. Let t be its number of distinct diameter endpoints, listed cyclically. Each consecutive terminal chord d_i has a corresponding convex boundary path, of length l_i; their sum is at most pi D. Choose a diameter partner for each terminal, and use the argument phi_i of the outward oriented diameter vector as its exposing angle. As in HULL-INCREMENT-ENERGY, these angles are cyclically ordered and their distinct starts are at circular separation at least 1/D. Outside at most four terminal intervals having angular gap > pi/2, the chord angle belongs to the open arc I_i=(phi_i+pi/2,phi_(i+1)+pi/2); interiors of these arcs are disjoint.

Fix one one-separated rank-two lattice Lambda (untranslated). Mark B terminal paths defective. For each other path suppose there is an angle theta_i on the circle and a vector v_i in Lambda, with chord error e_i=|d_i-R_theta_i v_i|. Let E=sum e_i over those paths. There is no upper bound on the number of distinct rotations. The angles may be chosen independently path by path, and absolute lattice translations are irrelevant.

For a union U of j circular arcs of total length a (overlap can be removed), let N(U) count the nondefective paths with theta_i in U. For L>=1 put K_L=(2L+2)^2. For every 0<h<1/2,

    N(U) <= 4 + pi D/L + E/h + K_L [D(a+2 pi j h)+3j].       (1)

Proof. Discard the large-angle paths and l_i>L, and those e_i>=h. Their counts are bounded by 4, pi D/L and E/h, respectively. On a surviving path, |d_i|>=1, v_i!=0, and |v_i|<=L+1/2. The number of such lattice increments is at most K_L by the disjoint half-unit disk estimate. The distance of the normalized vectors d_i and R_theta_i v_i is <=2 e_i/|d_i|, so their circular angle distance is <=pi e_i<=pi h. For any fixed possible v, the corresponding I_i therefore intersects the pi h-neighborhood of U+arg(v). That neighborhood has total length <=a+2 pi j h and at most j connected arc components. An arc of length b can intersect at most Db+3 of the I_i: starts inside it number at most Db+1 by the 1/D angular separation, and the remaining intervals that intersect it must cross its endpoints, at most two by disjoint interiors. If the neighborhood covers the circle the same bound follows directly from separation. Sum over components and over the at most K_L vectors, then add the discarded paths. This proves (1). It allows arbitrarily many different angles and makes no global lattice label assumptions.

## Weak limits must be absolutely continuous

Suppose D tends to infinity through triangle-free ORIGINAL global optimizers and that along this sequence B=o(D), E=o(D), under the chord-approximation hypotheses above. The verified original diameter multiplicity and the planar diameter-graph edge bound give t>=D; angular separation also gives t<=2 pi D. Define finite positive measures on the rotation circle

    mu_D = D^(-1) sum_nondefective delta_(theta_i).

Their masses are between 1-o(1) and 2 pi. Take any weakly convergent subsequence (finite bounded measures on a compact circle are weakly sequentially compact) with limit mu. For fixed L and finite union U of open arcs of length a, set h=min(1/4,sqrt(E/D)+D^(-1/2)). Eventually h->0 and E/(D h)->0. Dividing (1) by D and using the open-set weak-limit inequality gives

    mu(U) <= pi/L + K_L a.                               (2)

For any compact set C on the rotation circle with length a, cover it by a finite union of open arcs of total length arbitrarily close to a (outer regularity and compactness); (2) gives mu(C)<=pi/L+K_L a. Inner regularity of mu extends this to every Borel set C. For a=0 let L->infinity to obtain mu(C)=0. For 0<a<=1, choose L=a^(-1/3) and use K_L<=16L^2. Thus

    mu(C) <= (pi+16) a^(1/3).                             (3)

In particular every limit is absolutely continuous with respect to angular length, and has total mass at least one. No limit supported on a null set is possible. Taking L=16 in (2), any measurable full-mass support must have angular length >=(1-pi/16)/1156. The angle can be represented modulo the triangular lattice's pi/3 symmetry, but the result above simply uses angles on the full circle (the inequality is valid for any consistent choice of representatives).

This strictly extends a bounded-number-of-types obstruction in the following sense: even unboundedly many distinct rotations accumulating on a fixed compact null set cannot support a triangle-free optimizer sequence with the stated o(D) approximation and defective-path budgets. Indeed if the distance to that compact set tends uniformly to zero, the weak limit is supported there. The same conclusion holds if all but o(D) of the angles have distance tending to zero.

## Varying rotations within a path

One need not require an identical angle on every individual edge. Suppose each nonbad original boundary edge e has its own theta_e and v_e in Lambda, with sum of errors E0=o(D). Split into the same terminal paths, mark B=o(D) paths containing any bad edge. Let V be the sum, within the nonbad paths, of circular angle distances between consecutive edge phases, and assume V=o(D). Give each such path the representative theta_i of its first edge, even if all its edge phases differ. For paths of length <=L and individual summed error E_i^0<1, put v_i=sum v_e, and V_i equal to the path's angle variation. Then

    |d_i-R_theta_i v_i| <= E_i^0 + (L+1)V_i.

Indeed each phase is within circular distance V_i of the first, |R_theta-R_phi| as an operator is <= that circular distance, and sum |v_e|<=L+E_i^0. For fixed L the summed chord error over these paths is o(D). The paths with E_i^0>=1 number <=E0, and the long paths number <=pi D/L. Repeat the proof of (1) using these discards and the short-path error budget E0+(L+1)V; (2) and (3) still follow with the same constants. Thus the phase-measure result also applies with a sublinear total within-path rotation variation; it does not charge every change of rotation as a defective path.

## Exact scope

This is an angular distribution obstruction on original diameter terminals, not a proof of exact original distances. It neither derives E=o(D) and B=o(D) from genuine optimality nor excludes diffuse rotation measures (e.g. rotating shell phases). It isolates a new sufficient contradiction condition that does not require a bounded or slowly growing number of lattice types. Next: connect the bulk phase chart/strain estimates to terminal phase distribution or use the necessary diffuse rotation cost in a fixed-cardinality exchange.
