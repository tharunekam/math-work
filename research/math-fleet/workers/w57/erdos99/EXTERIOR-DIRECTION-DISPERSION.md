# Exterior direction dispersion and disk-patch rounding

2026-12-08 UTC, w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. Inputs: CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md, TERMINAL-TRACK-AND-RATE-BUDGET.md, TRACK-CROSSING-PHASE-CLUSTERS.md. The selected connected active skeleton is the one from those notes (contact-minimal triangle-free global optimizer); the hereditary original core need not satisfy its sharper row bound. Sections 1-2 do not assume the core contains all original sites.

## 1. A necessary dispersion of the exterior contact directions

Let S be a connected straight unit-contact graph of a finite one-separated planar set of diameter D>1. Write t for the number of diameter chords and L for the exterior facial walk length, counting repeated edge incidences. Assume L<=2t and all diameter endpoints belong to S. The ordered terminal arcs of CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md partition the exterior incidences into t projective consecutive diameter transitions; transition i consists of the two matched endpoint walks with total length r_i>=1. Their sum is L. Orient the near representatives d_i=q_i-p_i of the diameter vectors by lifting the projective order, including the antipodal lift at the seam. Set

    v_i=d_(i+1)-d_i = (q_(i+1)-q_i) - (p_(i+1)-p_i).

Then v_i is a sum of r_i signed original unit steps, has length >=1 by diameter-vector separation, and is perpendicular to the angular bisector of the consecutive diameter directions. The projective directions of v_i are cyclically ordered, and successive ones are separated by >=1/D: each oriented diameter gap is at least 2 asin(1/(2D))>=1/D, and consecutive bisectors differ by half the sum of consecutive gaps. This also holds at the seam by antipodal repetition.

Fix a finite set W of N oriented unit vectors closed under negation. Call an exterior incidence good if either of its orientations is within Euclidean vector error epsilon of a member of W, with 0<=epsilon<=1/4; let B be the number of remaining incidences. Since r_i are positive integers and sum r_i<=2t, at most t/2 have r_i>=3. Among the at least t/2 transitions with r_i<=2, at most B contain an exceptional incidence, since each incidence belongs to exactly one transition.

For each remaining transition replace the one or two signed steps by approximants in W. Their sum w lies in the finite set W union (W+W), and |w-v_i|<=2epsilon. In particular w is nonzero since |v_i|>=1. For any nonzero v,w, the difference of their normalized directions is at most 2|v-w|/|v| (insert w/|v| and use the reverse triangle inequality). The angle between normalized unit vectors is at most pi/2 times their Euclidean distance. Thus the projective angular distance between w and v_i is <=2pi epsilon. The possible nonzero w have at most N+N^2 projective directions. For each of those, an angular interval of radius 2pi epsilon on the projective circle contains at most 1+4pi epsilon D of the v_i directions, by their cyclic spacing. If the interval covers the whole circle, this bound remains valid by the same cyclic spacing. Counting yields

    B >= t/2 - (N+N^2)(1+4pi epsilon D).                (1)

In particular, a bounded number of exterior directions (N fixed, epsilon=0) leaves >=t/2-O(1) exceptional incidences. If every exterior unit direction is approximated by some of g rotated triangular-lattice phases, take N<=6g. With B=0 this implies

    (6g+36g^2)(1+4pi epsilon D) >= t/2.

Since L>=2D (the two exterior paths between a diameter pair each have length >=D) and L<=2t, we have t>=D. Therefore even a highly anisotropic interior with a single nearly crystallized phase cannot have its entire outer boundary in that phase with error tending to zero. This is a statement about original contact directions and diameter vectors, not about the perimeter of a new lattice packing.

## 2. Linear exceptional boundary tracks despite near-rhombus clustering

Apply the previous pruning in TRACK-CROSSING-PHASE-CLUSTERS.md on the selected skeleton with L+Q<=2t, t<=pi D. Put delta=10/D and m=ceil(D^(3/4)), D>=160. Its surviving tracks lie in at most g<=5pi D^(1/4) phase classes, each within angular error <150pi D^(-3/4) of one rotated triangular lattice. The same bound holds for Euclidean unit-vector error. This includes ALL tracks in the pruned graph's remaining vertex set, not just individual crossing faces. For sufficiently large D the error is <=1/4, so apply (1) with W the union of those lattice directions. The counting error is O(D^(3/4)): N=O(D^(1/4)), epsilon D=O(D^(1/4)). Thus

    B >= t/2 - O(D^(3/4)) >= D/2 - O(D^(3/4)).

An exterior incidence belonging to a surviving track is good, by definition of W. Hence at least this many exterior incidences belong to pruned tracks. Each track has exactly two ends counted as exterior or nonrhombic incidences, including zero-step tracks; consequently at least

    D/4 - O(D^(3/4))

distinct pruned tracks end on the exterior. This gives a linear boundary obstruction to extending the previous global direction clustering to all tracks. It does not say that these pruned tracks all have small original degree: their deletion degrees are <m, but earlier deletions can change degrees. Nor does it say that many near-rhombi meet them; the prior pruning bounds the total deleted near crossings above by M(m-1). The obstruction may be supported by a thin boundary layer, so it does not contradict the original quadratic near-triangle count.

The same argument works for m=ceil(D^a), any fixed 2/3<a<1. Then g=O(D^(1-a)), epsilon=O(D^(-a)), and the counting loss in (1) is O(D^(3-3a))=o(D). Thus linear boundary exception is not an artifact of the particular exponent 3/4.

## 3. Independent global positional rounding of a rhombic disk patch

Let R be a finite edge-to-edge union of unit rhombic bounded faces of the original contact graph, whose union is a topological closed disk with a simple polygonal boundary (no holes or pinches). Let its patch tracks be the opposite-edge components using only faces in R, so tracks of a larger graph can split upon restriction. As before, each track is a simple midpoint path from boundary edge to boundary edge with strictly monotone normal coordinate. The two ends are distinct, including if the patch has a single rhombus. Each arc has interior in the topological interior of the disk. Thus it separates the disk into two sides by the Jordan curve theorem. A patch unit edge is crossed by exactly its own track at its midpoint, and any other track is disjoint from that edge. Fix an orientation of each track's parallel unit edges by a vector u_T, and name the two sides minus and plus so every u_T edge crosses from minus to plus. Such naming is consistent: orient the track by increasing coordinate along J u_T; its oriented local left/right sides agree at all crossings. Each site lies strictly on one side of every track. Denote its plus-side indicator by I_T(x).

Suppose a single rotated triangular lattice phase approximates every patch track direction, and choose a unit lattice vector U_T with signed error e_T=|U_T-u_T|. Choose a base vertex x0 and let the translated lattice contain x0. Define for every vertex x

    q(x) = x0 + sum_T (I_T(x)-I_T(x0)) U_T.

For an oriented patch edge from a to b, the indicators of every other track are unchanged (the edge never crosses it), while the indicator for its own track changes by +1 or -1. Hence q(b)-q(a)=+U_T or -U_T exactly. The same indicator sum with u_T instead of U_T equals x-x0: it has the original increment on every edge and the patch graph is connected. Consequently

    |q(x)-x| <= sum_T e_T                           (2)

for EVERY vertex, without a rectangular grid, common step families, or a graph-diameter factor. The sum contains at most one error for each distinct patch track, not each crossing along a chosen walk. Equivalently the lattice-rounded edge increments integrate exactly; the cut-indicator argument provides a uniform error estimate.

There are exactly half as many patch tracks as boundary unit edges, since each track has two boundary ends and each boundary edge is one end. If all e_T<=epsilon and the boundary length is b, (2) is at most b epsilon/2. If sum e_T<1/2, two distinct original sites cannot round to the same site (their original separation is >=1). As all q are in one triangular lattice, they are one-separated, and every original patch contact is preserved as a unit contact. Every original rhombus has a unit diagonal after rounding: its four edges still form a parallelogram of unit lattice vectors, and injectivity excludes parallel or antiparallel sides, leaving angle pi/3 or 2pi/3. These triangles are in the rounded patch, NOT in the original set. No outside-site clearance or diameter control is asserted. The disk hypothesis matters: tracks ending on different boundary components of a holed patch need not separate it, and cut-indicator potentials need not exist there.

## Scope and continuation

The exterior dispersion estimate is an obstruction to global crystallization of ALL boundary directions on the selected skeleton. The previous pruning can still crystallize most interior directions approximately, and the original nonunit near-edge matching need not be supported by this skeleton. The independent disk-rounding lemma gives spatial coherence for a simply connected patch if its tracks belong to one phase with sufficiently small total error; it does not establish existence of a sufficiently large such patch with clear boundary or provide a strict diameter-shortening exchange. No unrestricted root solution, Lean build, independent review or upstream submission is claimed. A useful next step is to bound the near-rhombus loss at the linear exceptional boundary tracks or find a true global exchange that can discard them.
