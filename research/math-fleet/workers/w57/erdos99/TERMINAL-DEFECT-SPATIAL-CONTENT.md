# Spatial content of original terminal defects, independent of reference periods

2026-12-11 UTC, w57 generation 3, run w57-erdos99-20261205. Written mathematics, not independently reviewed or Lean-verified. Inputs pinned at b37480420cbccfceeb8780c9388ab2b915714c15: DIAMETER-COUNT.md (native original chord count), TERMINAL-PERIODIC-MOTIF-COMPLEXITY.md (written spectrum bound), DIAMETER-STAR-CUBIC-BUDGET.md (written support-function estimate using Oler and global optimality). This strengthens PERIODIC-DEFECT-COVER-CONTENT.md in the triangle-free case; it does not establish periodic approximation or prove the root.

## 1. Finite angular density in the actual original coordinates

Let A be an original optimizer of diameter D>=1600, H=conv(A), and translate by the first-harmonic center used in DIAMETER-STAR-CUBIC-BUDGET.md. Set

    R_- = D/2 - 1 - 6 sqrt(D),   R_+ = D/2 + 6 sqrt(D).

The support estimate there gives R_->0 and R_-<=h(theta)<=R_+ for every theta, so the closed disk of radius R_- is contained in H and H is contained in the disk of radius R_+ (the standard support halfspace representation of a compact convex set). In particular every boundary point has norm in [R_-,R_+].

Parametrize the counterclockwise polygon boundary by arclength s. Away from finitely many vertices write x=x(s), t=x'(s), n the outward unit normal; t=Jn where J is counterclockwise quarter-turn. A continuous unwrapped polar angle theta(s) has derivative

    theta'(s) = det(x,t)/|x|^2 = x dot n/|x|^2 >= R_-/R_+^2.

The formula follows by differentiating x=|x|(cos theta,sin theta) on each edge; since the origin is interior, the radial angle increases once around the boundary. The inequality holds almost everywhere and can be integrated across the finitely many corners. Between successive distinct original boundary sites arclength is at least their Euclidean distance, hence at least one. This holds for any subset of original boundary sites, not just diameter terminals. Thus cyclically consecutive polar angles of such a subset are separated by at least R_-/R_+^2. For a union U of j arcs of total angular length a (use disjoint components, or overcount),

    N(U) <= j + (R_+^2/R_-) a.                           (1)

For an explicit finite constant, R_+^2/R_- <= D/2+30 sqrt(D) for D>=1600. Put s=sqrt(D)>=40. Then R_->=D/3>0 by the prior estimate, and

    (D/2+30s) R_- - R_+^2 = 6s^3-(433/2)s^2-30s >= 0,

since s^3>=40s^2 and s^2>=40s. This verifies the displayed bound without an asymptotic estimate.

An arc crossing the seam is counted by lifting it; a full circle is also covered by the bound. Every original diameter endpoint is a strict hull vertex by the exposing inequality in DIAMETER-COUNT.md, so (1) applies to ANY subset of original diameter endpoints. Unlike counting chosen diameter-vector directions, this is a statement on spatial positions about a common original center, and its asymptotic angular density constant is 1/2, not 1.

## 2. Period-independent necessary spread of exceptional terminals

Suppose D tends to infinity along triangle-free ORIGINAL optimizers and let g be the number of original terminals represented by K periodic one-separated reference packings with total motif count M and uniform error eps<=1/16. The previous terminal spectrum bound is

    g <= K(2+2*pi*D/L) + 75 M L^2 + 800 M eps D L,        (2)

for 1<=L<=D. It gives g=o(D) if K is bounded, M=o(D) and M eps=o(1), as shown in that note. More generally allow K to grow: sufficient conditions are K^2 M=o(D) and K M eps=o(1). Indeed choose a(D) tending to infinity sufficiently slowly that a^2 K^2 M/D and a K M eps tend to zero; take L=K a(D), which eventually lies in [1,D] since M>=K>=1 and K^2 a^2 M=o(D). Each term of (2) divided by D tends to zero, including K/D.

For aggregate terminal positional error S, the same growing-K conclusion holds under K^2 M=o(D) and K M S=o(D). When S>0 choose eps=sqrt(S/(D K M)), eventually <=1/16. The discarded error count S/eps=o(D) and K M eps=o(1); use (2) on the remaining sites. For S=0 take eps=0. These are sufficient conditions, not established properties of actual optimizers.

Let E_D be the exceptional original terminal set, i.e. the terminals not assigned to the reference classes (before any high-error discard). The verified original chord count and the endpoint count of the preceding note give |E_D|>=D-o(D). Define finite measures on the angle circle

    nu_D = (1/D) sum_{p in E_D} delta_(arg p).

Their masses are bounded by pi, since the original hull perimeter is <=pi D and consecutive boundary sites are one-separated. Every weak limit nu has total mass >=1. From (1), R_+^2/(D R_-)->1/2. For any fixed finite union U of open arcs the open-set weak-limit inequality gives nu(U)<=|U|/2. Cover compact sets by finite unions of open arcs with total length arbitrarily close to their angular measure; inner regularity extends the bound to all Borel sets. Thus

    nu <= (1/2) dtheta,    nu(circle)>=1.                 (3)

In particular no limiting exceptional-terminal measure is carried by a set of angular length less than 2 radians. The normalized spatial measures on p/D are supported in the limit on the radius-1/2 circle because R_-/D,R_+/D->1/2. Their angular projections are nu, and their limits are dominated by arclength on that circle, with mass at least one. This is a spatial localization obstruction, not a phase-angle measure as in BOUNDARY-PHASE-MEASURES.md. If one additionally uses the written stronger original protected-terminal count >1.47D-pi from DIFFERENCE-BODY-TERMINAL-BOUND.md, the same argument restricted to protected exceptional terminals gives mass >=1.47 and angular support length >=2.94 radians; this additional constant has no new kernel verification.

## 3. Independent disk-cover content bound

For any finite one-separated set of original diameter terminals contained in a disk of radius r>=1, all its points are strict hull vertices of the original A and hence extreme in their own convex hull. If there are at least three, its cyclic polygon has perimeter at least their number and at most 2*pi*r by perimeter monotonicity. For two the doubled chord is at least two and <=4r; for one the conclusion is immediate. Therefore the disk contains at most 2*pi*r terminals. This step does not require the near-round support estimate or optimality.

For a disk cover of all but q=o(D) exceptional ORIGINAL terminals, radii r_j>=1, summing this bound gives

    sum_j r_j >= (|E_D|-q)/(2*pi) >= (1-o(1)) D/(2*pi).    (4)

Overlap causes no issue because the sum only overcounts. This is independent of the reference period lengths and does not require convex island merging. It strengthens the previous Oler-based Omega(D/H) cover conclusion under the stated small terminal spectrum/positional error hypotheses.

There is a sharper bound for mesoscopic disk covers: assume max_j r_j=o(D). Two points x,y in one disk have |x-y|<=2r_j and |x|,|y|>=R_-, so their smaller polar angle is <=2 arcsin(r_j/R_-), by |x-y|^2 >= 4 R_-^2 sin^2(angle/2). Eventually this upper angle is <=pi/3 uniformly. A family of circular angles with pairwise smaller distance <=alpha<=pi/3 lies in an arc of length <=alpha: unwrap about one chosen angle in [-alpha,alpha], then its extreme difference is <=2alpha<pi and must itself be <=alpha. Thus (1) for the disk gives

    N_j <= 1 + (2 R_+^2/R_-) arcsin(r_j/R_-)
        <= 1 + (2+o(1)) r_j,                            (5)

where the o(1) is uniform over the disks because max r_j=o(D), R_+/R_- tends to 1, and arcsin(t)/t tends to 1 at zero. Hence for covers with number of disks m=o(D) as well,

    sum_j r_j >= (1/2-o(1))D.                           (6)

No assumption about mutual disjointness, disk centers, or interiors is made. If there are order-D singleton-sized disks, use (4) instead.

## Scope and gap

This is a new necessary spatial spread condition using actual original optimality (via the prior support estimate and original chord count). It excludes placing the exceptional terminal set in a bounded number of submacroscopic disks or in a limiting angular null set, even when reference periods grow at the rates in section 2. It is compatible with a diffuse defective boundary shell. Neither the native n/12 near-nonunit matching nor a bulk O(D) strain estimate establishes the reference approximation or rules out such a shell. No exact original unit triangle, strict competitor, independent review, or new Lean acceptance is asserted.
