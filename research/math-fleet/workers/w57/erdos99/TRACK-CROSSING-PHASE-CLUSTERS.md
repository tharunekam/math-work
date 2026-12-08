# Global rhombus-track crossing graph and near-lattice direction classes

2026-12-08 UTC, w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. The track construction uses RHOMBUS-TRACK-DEFECTS.md and TERMINAL-TRACK-AND-RATE-BUDGET.md. All sites in these lemmas retain their original coordinates. A direction class below is NOT a common translated lattice of sites.

## 1. Every pair of tracks crosses at most once

Let G be the straight unit-contact graph of a finite connected one-separated triangle-free planar set, with exterior facial walk length L (bridge incidences counted twice). Every bounded face of length four is a simple unit rhombus. Put Q=sum over bounded faces of (length-4). Each other bounded face has length at least five, and its total incidence budget P satisfies P<=5Q.

On the set of unit edges form the auxiliary graph connecting opposite edges of every rhombic face, with one link for each opposite pair. Each unit edge has degree at most two in this graph: each of its two face incidences gives at most one link. A component is a track. Its edges all have the same unoriented direction u. Realize each link as the segment joining the two opposite-edge midpoints inside the corresponding rhombus. Orient a nontrivial track in the direction of increasing coordinate along a fixed unit normal n to u. At every successive rhombus the midpoint coordinate increases, since the next face is on the opposite side of the shared edge. Therefore no track is a cycle, and every component is a path, including isolated edges (zero-step tracks). Each of its two ends corresponds to one incidence of a unit edge in the exterior or a nonrhombic bounded face, with both incidences counted for isolated edges. If M is the number of tracks, this gives the exact identity

    2M = L + P <= L + 5Q.                         (1)

A rhombus has both diagonals strictly longer than one, hence the angle of its two unit directions modulo reversal is strictly greater than pi/3. Its two opposite-edge links belong to different tracks and cross at the center. Conversely, distinct tracks can intersect only in the interior of a common rhombus, since their links otherwise lie in disjoint open faces or end at the midpoint of a shared unit edge (which determines a unique track).

For a track of direction u the oriented tangent of each link is a unit vector making angle strictly less than pi/6 with n: the link is a translate of the other unit side, and its angle with the inward normal is in (-pi/6,pi/6). Thus its tangent cone is a fixed open cone of aperture pi/3. If tracks A,B cross, choose signs of their normals so that their oriented angle difference is in (pi/3,pi/2]. This is possible by the rhombus angle condition, reversing either path if needed. Use the bisector of the two normals as the horizontal coordinate, with the perpendicular coordinate as vertical. Both tangent cones lie strictly in the positive horizontal half-plane, since their extreme angles from the bisector are at most pi/4+pi/6<pi/2. Moreover their slope intervals are strictly ordered and disjoint, since the normal separation is greater than pi/3. The two tracks are graphs of continuous piecewise-linear functions over their horizontal projection intervals. On the overlap of those intervals, the difference of the functions is strictly monotone (partition into the finitely many linear pieces; each slope difference has the same strict sign). It can vanish at most once. Hence no two tracks share two distinct rhombi.

The graph X on the M tracks, with one edge per rhombic face, is consequently a simple graph. It is triangle-free: a triple of pairwise crossing tracks would have three unoriented directions with pairwise circular distance >pi/3 on the circle of length pi. In circular order their three gaps would each exceed pi/3, an impossibility. In particular the number F4 of rhombi satisfies

    F4 <= floor(M^2/4).                           (2)

For completeness, for each graph edge xy the neighborhoods of x and y are disjoint, so deg x+deg y<=M. Summing over edges gives sum deg^2<=M F4. Cauchy gives 4F4^2<=M sum deg^2; combine and divide if F4>0.

There is also a geometric bound: each track link advances its normal coordinate by >sqrt(3)/2, and every midpoint lies in the convex hull of the original set, whose width is at most its diameter D. A track of positive degree in X therefore has fewer than 2D/sqrt(3) links, each of which is a distinct crossing. Summing degrees yields F4<=MD/sqrt(3). This argument does not require every hull site to be a terminal, a simply connected rhombic patch, or any global optimality.

## 2. Global direction clustering of almost-unit rhombi

For a rhombus F let e_F be its acute angle minus pi/3, in (0,pi/6]. Let X_delta be the subgraph of X keeping just the edges with e_F<=delta, where 0<delta<=pi/6. Assign every track the argument of its unit direction as a phase in R/((pi/3)Z). This is independent of its orientation. The geodesic distance between the two track phases at any edge of X_delta is exactly e_F, hence at most delta. This uses the same phase metric as RHOMBIC-GRID-PHASE-ROUNDING.md but does not require a rectangular patch.

Fix an integer m>=1. Iteratively remove any vertex whose current degree in X_delta is <m, together with its current incident edges, until none remains. At most M(m-1) edges are removed, as each is removed only once. Every remaining connected component has at least m+1 vertices and minimum degree >=m, so there are at most M/(m+1) components. Its graph diameter is strictly less than 3M/(m+1): along a shortest path of length ell, the closed neighborhoods of the vertices at indices 0,3,6,... are disjoint, each has size >=m+1, and floor(ell/3)+1>ell/3. Summing their sizes proves the bound.

Choose one representative phase in each remaining component. By the phase triangle inequality along a shortest path, the phases of ALL its tracks lie at circular distance <3M delta/(m+1) from the representative. Thus, with at most M(m-1) exceptional delta-good rhombi, all the remaining delta-good rhombi can be assigned to at most M/(m+1) classes. Both side directions of every assigned original rhombus are within angular distance <3M delta/(m+1) of unit directions of a single rotated triangular lattice for its class. A Euclidean unit-vector discrepancy is at most the angular discrepancy. Components need not be spatially connected as sets of rhombi; the paths connecting their track vertices can run across other faces along the same track. No common translation, vertex rounding, or permissible exchange of sites is asserted.

Apply this to the selected contact-minimal triangle-free optimizer skeleton with diameter D, t diameter chords, and the prior inequality L+Q<=2t, t<=pi D. Then (1) gives M<=5pi D. For D>=160 take delta=10/D (less than pi/6), and m=ceil(D^(3/4)). Apart from at most 5pi D^(7/4) of its almost-unit rhombi, there are at most 5pi D^(1/4) direction classes, each with angular discrepancy less than 150pi D^(-3/4). These are uniform quantitative bounds at the original coordinates. Indeed m-1<D^(3/4) and m+1>D^(3/4). For fixed epsilon>0 one can instead choose m=floor(epsilon D/(5pi))+1: at most epsilon D^2 exceptions, at most 25pi^2/epsilon classes, and discrepancy <750pi^2/(epsilon D). Bounds larger than the available count are simply vacuous.

By RHOMBUS-TRACK-DEFECTS.md every original vertex-disjoint near-unit triangle localized to a rhombic face selects a distinct such face with e_F<10/D (using sides <=1+8/D). Therefore the same exception and class bounds hold for the rhombus-localized portion of the original near-triangle packing, if a selected skeleton at the original coordinates with the stated row bound is available. For a selected optimizer the quantitative triangle packing applies to that optimizer itself; it is not legitimate to identify its near triples with those of a different original optimizer. For an arbitrary original hereditary skeleton only the general M-dependent bounds are claimed unless its own L,Q estimates have been established.

More generally, if a given original-coordinate skeleton has M=O(D) and sum_F e_F=O(D), the same pruning with delta=D^(-1/2), m=ceil(D^(3/4)) leaves all but O(D^(7/4)) rhombi in O(D^(1/4)) classes, each with O(D^(-1/4)) angular discrepancy: discard O(D^(3/2)) bad-angle rhombi before pruning by Markov's inequality. This conditional assertion uses the total angular-excess estimate only as an input, not as a proof that the skeleton has quadratic size.

## 3. Independent rate-transfer bound through inefficient terminal transitions

Use the notation of TERMINAL-TRACK-AND-RATE-BUDGET.md on the selected skeleton, for a velocity neutral on all unit and diameter edges. Let k be the number of distinct diameter endpoints and let K=L-k be the sum of the excess arc lengths over the one- or two-edge minimum for each projective terminal transition. Assume the diameter angular rates have distinct extremes; normalize them to [0,1] with both extremes attained by subtracting a rigid rotation and scaling. Let E be the exterior incidence overshoot sum of FINITE-SPECTRUM-AND-RATE-GAPS.md. For a transition let r be its total exterior arc length and E_i the overshoot sum on those arcs. In bisector coordinates let the diameter vectors be D(c,-a), D(c,a), where c=cos(delta_i/2)>0, a=sin(delta_i/2). Differentiated vector closure along the two endpoint arcs gives

    Dc (s_{i+1}-s_i) = sum_j sigma_j s_j (unit step_j)_x,

where sigma_j=+1 on one arc and -1 on the other. The signed horizontal components sum to zero (the diameter vector difference has no horizontal component). Center the unit rates at 1/2. Since |s_j-1/2|<=1/2+dist(s_j,[0,1]), this implies

    |s_{i+1}-s_i| <= (r/2+E_i)/(Dc).

A more precise bound for the same transition is

    |s_{i+1}-s_i| <= (sqrt(r^2-4D^2 a^2)/2+E_i)/(Dc).        (3)

Indeed orient each arc step with its signed coefficient sigma_j, so their sum is the diameter vector difference (0,2Da). Let x_j,y_j be their coordinates. Cauchy (or the triangle inequality on (|x_j|,y_j)) gives (sum |x_j|)^2+(2Da)^2<=r^2. This establishes (3), including arcs with backward steps.

Choose the shorter angular arc on the projective direction circle between a minimum-rate and a maximum-rate chord. The sum of its angular gaps is <=pi/2, so each c>=1/sqrt(2). On efficient shared-endpoint transitions the rates lock exactly; on efficient two-changed-endpoint transitions the earlier attenuation gives a difference <=(1+E_i)/(D sqrt(D^2-1)). On inefficient transitions r is the minimum (at most 2) plus positive integer excess, hence r<=3 times that excess. The endpoint arcs partition exterior incidences across the full projective period; thus the sums of their excesses and overshoots on the chosen subarc are <=K and <=E. Summing and using t<=pi D proves

    1 <= (t+E)/(D sqrt(D^2-1)) + sqrt(2)(3K/2+E)/D.          (4)

This improves the direct per-edge variation estimate in the low-defect regime: if K=o(D) and E=o(D), nonconstant neutral diameter rates are impossible for sufficiently large D. For E=0, (4) implies K >= (sqrt(2)/3) D (1-pi/sqrt(D^2-1)). No claim that actual optimality forces K or E sublinear is made. Inequality (3) also retains information when inefficient endpoint arcs are almost straight, rather than charging their entire length.

## Scope and remaining obstacle

These are conditional structural lemmas, not a proof of an exact triangle. The track graph is simple and triangle-free and provides quantitative global clustering of directions of many original near rhombi, independently of individual clean rectangular patches. It does not prove that the large near-edge matching localizes mainly to these rhombi, does not control translations of the grains or terminal directions, and does not give a separation-preserving global replacement. The neutral rate-transfer lemma requires a neutral velocity with nonconstant diameter rates and the selected terminal order/row bounds. No arbitrary motion or strict diameter shortening follows. No Lean replay or independent review was run; no upstream proof or submission.
