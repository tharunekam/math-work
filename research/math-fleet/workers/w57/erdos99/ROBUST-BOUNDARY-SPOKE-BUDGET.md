# Robust spoke variation and diameter-gap counting for approximate lattice attachments

Written mathematics for w57-erdos99-20261205, generation 5 support. Not Lean-verified or independently reviewed. Inputs: BOUNDARY-SPOKE-MONOTONICITY.md (26b0b7c), DIAMETER-ANCHORED-ANGULAR-CAPACITY.md (3c760bc), and the original optimizer diameter multiplicity (native run 47478956837). This strengthens the previous exact discrete-spectrum argument to perturbed grains and near-unit boundary edges. It uses no assumption of periodic counting in the core.

## 1. Local variation with a nearly unit boundary

Take a finite one-separated triangle-free planar set A of diameter D with nondegenerate hull. Enumerate all original boundary sites p_i counterclockwise, including collinear subdivisions. Let L_i=|p_(i+1)-p_i| and t_i be lifted outgoing edge directions. Fix 0<=eta<=1/100. Call p_i good if L_(i-1),L_i<=1+eta and an original strictly interior unit neighbor q_i has been chosen from the reference set. Write B for the number of bad vertices. Use a consistent lift phi_i for the unit spoke q_i-p_i, inside the interior cone. Put alpha=acos((1+eta)/2). One-separation from the two boundary neighbors gives

    t_i+alpha <= phi_i <= t_(i-1)+pi-alpha.

In particular alpha>=pi/3-eta: the derivative of acos(L/2) in L has absolute value 1/sqrt(4-L^2)<1 for 1<=L<=1.01. For two consecutive good vertices the relative spoke angles a=phi_i-t_i, b=phi_(i+1)-t_i both belong to [alpha,pi-alpha]. If q_i and q_(i+1) are distinct and b>a, put d=b-a. In coordinates with the shared boundary edge horizontal, the squared neighbor distance equals

    L_i^2 - 4 L_i sin((a+b)/2) sin(d/2) + 4 sin(d/2)^2.

Here sin((a+b)/2)>=sqrt(1-(1+eta)^2/4)>=0.86 and sin(d/2)<=(1+eta)/2<=0.505. Therefore L_i sin((a+b)/2)-sin(d/2)>=0.35. Using sin(d/2)>=d/pi and one-separation of the DISTINCT neighbors gives

    (phi_(i+1)-phi_i)_+ <= pi*(L_i^2-1)/1.4 <= 5*(L_i-1).        (1)

If the two neighbors coincide, do not apply (1). Count such good-good transitions separately as C. Triangle-freeness implies every such shared edge has L_i>1. In the exact unit case C=0. This distinction is essential: nearly unit boundaries can have common inward neighbors even without exact triangles.

Remove edges incident to bad sites and the C collision edges from the boundary cycle. Each resulting nontrivial good run has net clockwise spoke drop at most pi/3+2eta, by the endpoint angle inequalities and nonnegative total exterior turn. There are at most B+C runs when B+C>0. Define E_* as the sum of L_i-1 over surviving good-good noncollision edges. Then (1), and the identity total absolute variation = net clockwise drop + twice the positive counterclockwise variation, give

    V := sum_surviving |phi_(i+1)-phi_i|
       <= (B+C)*(pi/3+2eta)+10 E_*.                               (2)

If B=C=0, the full cyclic lift increases by 2pi around the boundary, so the net clockwise drop is -2pi and V<=10E_* as well. Always E_*<=P-b where P is hull perimeter and b is the number of original boundary sites. If eta=0, (1) and (2) recover exact monotonicity. Neither (1) nor (2) uses optimality.

## 2. Approximate lattice grains

Assign each chosen inward neighbor q_i a grain and a label x_i in a translate/rotation of the exact unit triangular lattice, with |x_i-q_i|<=epsilon. Labels need not be original sites. Let r>=1 count the distinct unoriented unit directions of the grain lattices (r<=3s for s grains). Let G count surviving edges across distinct chosen grains. For a parameter tau>0 assume

    2 epsilon<1, eta+tau+2 epsilon<sqrt(3)-1.

For a surviving same-grain transition with |phi_(i+1)-phi_i|<=tau, the label difference is nonzero since the distinct original neighbors are one-separated. Its length is at most 1+eta+tau+2epsilon<sqrt(3), since the chord between two unit spokes is bounded by their angle difference. Exact triangular lattice lengths are 1 or >=sqrt(3), so the label difference has length one. If e_i is the oriented boundary unit tangent,

    |(x_(i+1)-x_i)-e_i| <= eta+tau+2epsilon.

The projective angle distance of e_i to a grain unit direction is thus at most alpha_*=(pi/2)*(eta+tau+2epsilon), using the chord lower bound 2*angle/pi for angles in [0,pi]. Its outward normal is in one of r projective angular windows of radius alpha_* around the grain normals. The number of all surviving edges with variation exceeding tau is at most V/tau, by (2). No discreteness of the actual original neighbor distances is assumed.

## 3. Count diameter gaps, not arbitrary boundary directions

For the original diameter directions modulo pi, write k for their number and I_j for the open cyclic gaps of lengths g_j. The earlier paired-gap identity gives the total original boundary length in either lift of I_j as integral_I_j w, with 1<=integral_I_j w<=D*g_j. Every gap contains at least one original boundary edge normal, no normal lies at a diameter direction, and g_j>=1/D.

For any projective arc of length a<pi, at most D*a+2 gaps intersect it: at most two meet its endpoints without being contained in it, and each wholly contained gap has length >=1/D. The bound remains true for a seam-crossing arc by cyclic lifting. For the r windows above, at most 2r+D*pi*r*(eta+tau+2epsilon) gaps intersect their union. Select one original boundary edge from every gap; selections are distinct. Outside these windows every selected edge is incident to a bad vertex (at most 2B), a collision edge (at most C), a grain switch (at most G), or a surviving edge with variation >tau (at most V/tau). Consequently

    k <= 2B+C+G+2r + D*pi*r*(eta+tau+2epsilon)
         + ((B+C)*(pi/3+2eta)+10 E_*)/tau.                        (3)

This finite inequality uses original geometry only. For an original triangle-free global optimizer the verified chord multiplicity gives k>=D, yielding the same upper bound for D. No general angular-window capacity estimate or asymptotic circularity is required.

For an entirely unit-spaced boundary attached to a single approximate lattice (eta=0, C=G=E_*=0, r<=3), take epsilon<=1/200, tau=1/20. Then

    D <= (2+20*pi/3)*B + 6 + (9*pi/50)*D.

For D>=160 this forces B>=D/60 (in fact a slightly larger constant), using pi<22/7. More generally the same estimate holds with B counting vertices missing one of the two exact unit edges or a unit contact to a reference interior site within epsilon of that lattice; if m counts nonunit boundary edges and u missing reference attachments, 2m+u>=B>=D/60. In contrast to the prior exact spectrum result, the original reference neighbors need not be on the lattice at all.

For a fixed bounded number of grains, if eta,epsilon tend to zero and B+C+G+E_*=o(D), choose a fixed sufficiently small positive tau (e.g. 1/(4*pi*r_max)), and (3) contradicts k>=D for sufficiently large D. Thus a nearly unit boundary with coherently labeled, almost complete unit attachments must have a linear defect budget in the collision, missing-attachment, grain-switch or accumulated positive-length terms. This is a conditional restriction on ORIGINAL global optimizers, not on a replacement.

## 4. Collision alternative gives original almost-unit triangles

For each of the C collision edges the three original sites (p_i,p_(i+1),q_i) are distinct, with sides 1,1,L_i and 1<L_i<=1+eta. At most two collision triples contain any given boundary site. At most five contain any given interior site: its original unit neighbors have pairwise angular separation strictly greater than pi/3 by triangle-freeness, hence at most five, and the corresponding edges form a subgraph of the boundary cycle with at most five edges. Greedily selecting one triple deletes at most seven triples including itself (one extra per boundary endpoint and four extras at its interior site). Therefore there are at least ceil(C/7) mutually site-disjoint original collision triangles. When eta>0, their nonunit squared distances exclude every rational denominator q<1/(2eta+eta^2); for eta=8/D, D>=800, this is the inherited D^2/(16D+64) arithmetic threshold. These boundary witnesses are not claimed disjoint from the previously obtained bulk matching, nor do they force equality.

## Scope

The exact unrestricted Erdős 99 target remains open. The approximate-triangle and high-denominator matching results alone do not establish the existence of a reference labeling, small E_*, or a small collision count. The new bound separates quantitative spoke rotation, genuinely shared inward sites, and grain switching, with exact dependence on the diameter spectrum. No upstream filing or kernel acceptance is claimed. Next useful task: compare the linear defect budget (particularly the collision alternative) against global boundary-core refill, or show true optimality forces the near-boundary reference attachments with smaller defect budget.
