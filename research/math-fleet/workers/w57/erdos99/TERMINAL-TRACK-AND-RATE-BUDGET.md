# Terminal track obstruction and efficient angular-rate transitions

2026-12-08 UTC, w57 generation 2. Written mathematics only; not Lean-verified or independently reviewed. Uses the selected contact-minimal triangle-free global optimizer skeleton S and its exterior-walk inequality from CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md and CONTINUOUS-FLEX-CYCLE-RIGIDITY.md. This is not a statement about every original optimizer before selection.

## 1. A marked-hull-edge track budget

Let S be a finite noncollinear one-separated planar point set with connected straight unit-contact graph, no unit triangle, and diameter D>1. Let t count unordered diameter chords and k count their distinct endpoints. Assume k>=3. Write L for the exterior facial walk length, counting bridge incidences twice, and Q for the sum over bounded faces of (facial walk length minus 4). Assume L+Q<=2t, as supplied by the selected-core row and face bounds in the earlier notes. In particular Q>=0: a bounded face of length 4 is a simple rhombus, and any other bounded face has length at least 5.

Choose exposed occurrences of the k terminal vertices on the exterior walk in convex-hull order, as justified in CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md. They partition the walk into k positive-length arcs. Let B count those arcs of length exactly one. These are distinct actual convex-hull unit sides, not merely chords between consecutive terminals. Indeed mark an exposed occurrence of every other extreme vertex too; the marked occurrences are in cyclic hull order, so no other extreme vertex can occur between the ends of a one-edge arc. No site can lie strictly between its ends on the unit segment by separation. Each of these B sides has strictly exposed endpoints, and L>=B+2(k-B), i.e. B>=2k-L.

Generalize the track argument in RHOMBUS-TRACK-DEFECTS.md to these B marked sides (no assumption that all hull sites are terminals). Start at each marked side and follow the midpoint-to-opposite-midpoint track across each successive simple rhombic face, as in that note. The normal coordinate strictly increases and the track terminates. A success terminates at the outward incidence of another marked side. Reversing the track recovers the start, so successes pair sides and failures have distinct terminal incidences. A failure ends at an outward incidence not among the B marked sides or at an incidence of a nonrhombic bounded face. There are at most L-B+5Q such incidences: each face of length j>=5 has j<=5(j-4).

There are at most four successful starting sides. For each unoriented direction there can be at most two marked sides (one on each parallel supporting line, since marked endpoints are extreme and a supporting face is a single segment). Distinct successful directions have alternating endpoint midpoints on the convex hull boundary. Their interior tracks intersect by disk separation. An intersection must occur in the interior of a common rhombus, not at an edge midpoint, because the tracks have distinct edge directions. The smaller unoriented angle between their directions must exceed pi/3: otherwise the rhombus's short diagonal is less than 1 or is an exact unit edge giving a triangle. At most two distinct unoriented directions can have all pairwise circular distances >pi/3 on the circle of length pi. This proves

    2B <= L + 5Q + 4.

Combining B>=2k-L and L+Q<=2t yields

    4k <= 3L+5Q+4 <= 6t+2Q+4,
    Q >= 2k-3t-2,
    k <= (5t+2)/3.                           (1)

For the last inequality use Q<=2t-L<=2t-k. In particular when t>2 the diameter graph cannot be a matching (which would have k=2t). At least (t-2)/3 projective consecutive chord transitions share a matched endpoint: their exact count is 2t-k by the normal-fan argument of CONTINUOUS-FLEX-CYCLE-RIGIDITY.md. Also (1) gives a linear face-defect lower bound whenever k/t exceeds 3/2 by a fixed amount. These are conditional consequences of the selected row bound, not consequences of diameter geometry alone. The original nonunit matching of near-unit edges is a different graph.

## 2. Efficient terminal transitions and local rate transfer (independent of the track bound)

Suppose v is a velocity field neutral on all active unit and diameter edges. For an oriented row d=y-x write -J(v_y-v_x)=alpha_d d, with J the counterclockwise right-angle rotation. The rate alpha_d is unchanged by reversing d. Consider successive projective diameter directions, using the oriented antipodal lift at the seam, with vectors d=q-p and e=s-r of length D, gap delta in (0,pi), and matched endpoint displacements z=r-p, w=s-q. In bisector coordinates d=D(c,-a), e=D(c,a) with a=sin(delta/2), c=cos(delta/2). The normal-fan support inequalities imply w_y>=c|w| and -z_y>=c|z| (as in CONTINUOUS-FLEX-CYCLE-RIGIDITY.md). The corresponding endpoint arcs on the exterior walk have total integer length r_i; the sum over one projective period is L, because the two endpoint sequences partition the walk once each over the full oriented cycle, and antipodal repetition exchanges the sequences. The sum of the minimum possible arc lengths (one for a shared endpoint, two for two changed endpoints) is k.

Call a transition efficient if its arc length is this minimum. At an efficient shared-endpoint transition the other endpoints are joined by a unit row. The two diameter rows and the unit row form a noncollinear rigid triangle of lengths D,D,1, so all three angular rates are equal (differentiate its vector closure; the two distinct diameter vectors are independent). This is a triangle of mixed active lengths, NOT a unit equilateral triangle.

At an efficient two-changed-endpoint transition, |z|=|w|=1, w-z=(0,2Da), hence z_x=w_x=b, w_y=-z_y=Da. The support inequalities imply Da>=c and |b|<=a. The unit length also gives Da<=1, so c>=sqrt(1-1/D^2). The differentiated vector closure is
    alpha_e e-alpha_d d = alpha_w w-alpha_z z.
Taking its two coordinates gives exact identities
    alpha_e+alpha_d = alpha_w+alpha_z,
    Dc(alpha_e-alpha_d) = b(alpha_w-alpha_z).
Consequently
    |alpha_e-alpha_d| <= |alpha_w-alpha_z|/(D sqrt(D^2-1)).      (2)
This is a second-order-in-D attenuation of diameter angular-rate differences across efficient two-endpoint transitions. It does not require rational, analytic or finite-spectrum motions. In an actual differentiable feasible motion preserving all active lengths the same pointwise statement holds wherever the terminal order and efficient arcs persist. No assertion about nonneutral rates is made.

The number of inefficient transitions is at most L-k<=2t-k. In particular at least (2t-k)-(L-k)=2t-L>=Q shared-endpoint transitions have exact unit arcs and lock the two associated diameter rates. For a consecutive run consisting only of efficient transitions, if the range of unit angular rates is R, summing (2) bounds the range of diameter rates in that run by its number of two-changed-endpoint transitions times R/(D sqrt(D^2-1)). Since t<=pi D, this is at most pi R/sqrt(D^2-1). If all transitions are efficient, the same bound holds for the full diameter rate range. More generally any two diameter chords connected by an efficient cyclic subwalk obey this inequality. The remaining inefficient arcs may carry substantial changes, and the unit rate range R need not be comparable to the diameter rate range.

## Scope

The marked-track argument rules out a matching of diametral chords on the selected skeleton at t>2, not the >n/19 disjoint nonunit near edges in the original configuration. The rate-transfer identities supply exact constraints for the neutral velocity problem, not existence of a weak motion, not a strict diameter-shortening deformation, and not rigidity of arbitrary analytic flexes. A useful next step is to bound angular-rate variation through inefficient transitions using true optimality and the nonrhombic face excess. No root proof, Lean replay, independent review or official submission.
