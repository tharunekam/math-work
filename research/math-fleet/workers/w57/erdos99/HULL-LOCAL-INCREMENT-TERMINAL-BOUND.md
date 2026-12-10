# Hull-local increment terminal bound without positional phase coherence

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205. Written mathematics only, not independently reviewed or Lean-verified. Extends ONE-SIDED-TERMINAL-GRAIN-COUNT.md and OUTER-WALK-DIRECTION-DEFECTS.md in the convex hull setting. No global label injectivity, bounded positional error, common translation, or period cancellation is assumed.

## Statement

Let A be a finite planar one-separated set of diameter D>=1 with nondegenerate convex hull. Include collinear boundary sites when subdividing its counterclockwise polygonal boundary into edges. Let t count its distinct diameter endpoints. For each terminal p choose any original diameter partner q(p). Assign each hull edge either a bad mark or one of R rank-two untranslated lattices of minimum distance >=1. For each nonbad directed hull edge e assume a vector z_e of its assigned lattice satisfies |e-z_e| <= 2 eta, where 0<=eta<=1/16. There is no consistency requirement between z_e at different edges.

Cut the boundary at all terminals into t disjoint positive-length edge paths. Call a path defective if it contains a bad edge or uses more than one assigned lattice. Let B count these paths. In particular B is at most the number of bad edges plus the number of adjacent nonbad edge type changes (cyclically). For every 1<=L<=D,

    t <= B + 4 + pi D/L + 25 R L^2 (3+12 eta D).        (1)

The nondefective path count is controlled by local increments alone, not closeness of its endpoints to a common translated lattice. This applies in particular if boundary edges belong to retained Delaunay grains of INTEGER-BURGERS-CUTS.md: their assigned lattice is the grain orientation and their rounding error is <2 eta, even if positional errors accumulate around holes. Indeed the estimate already applies to the direction grains before period correction.

## Proof

As in ONE-SIDED-TERMINAL-GRAIN-COUNT.md, v(p)=p-q(p) has norm D and strictly exposes p. For distinct terminals p,r, the crossed-diameter midpoint identity gives |p-r|<=|v(p)-v(r)|, so chosen v are one-separated and cyclically ordered as the terminals. Write phi_i for their directions and alpha_i for the positive angular gap to the next one; sum alpha_i=2 pi. The case t<=2 is immediate from (1). Discard at most four gaps with alpha_i>pi/2, all B defective paths, and paths of length S_i>L. The convex perimeter <=pi D, so at most pi D/L paths belong to the last category.

Consider a surviving path p to r, with alpha<=pi/2 and chord d=r-p. In counterclockwise traversal every directed boundary edge of this path has outward normal in the closed angular interval [phi_p,phi_r] (with seam unwrapped). Indeed the chosen exposing normals lie in the respective open normal cones at the two endpoints, and the edge normals are encountered between them in the usual cyclic order of the convex normal fan. Subdivision into collinear boundary edges only repeats normals. Hence all edge directions lie in the common angular interval of width alpha whose endpoints are phi_p+pi/2 and phi_r+pi/2. Project onto its central direction to obtain |d|>=S_i cos(alpha/2)>=S_i/sqrt(2). This is the crucial convexity estimate unavailable for general exterior graph walks.

All edges of this path use the same untranslated lattice. Its lattice displacement z=sum z_e obeys

    |z-d| <= 2 eta * (# edges) <= 2 eta S_i <= 2 sqrt(2) eta |d| <= 3 eta |d|.

The middle inequality uses one-separation of the original boundary sites. Since |d|>=1 and 3 eta<1, z is nonzero and d dot z>0. The sine of their angle is <=|z-d|/|d| (cross with z and divide by |z||d|), so the angle is <=6 eta by arcsin x<=2x for 0<=x<=1/2. Also |z|<=(1+2 eta)S_i<=2L, without needing a bound on the absolute error of either endpoint.

The strict exposing inequalities place arg d inside the open interval I_i=(phi_i+pi/2,phi_i+pi/2+alpha_i). These intervals have disjoint interiors around the circle. For each fixed nonzero z, all intervals using z intersect the closed angular arc of half-width 6 eta around arg z. At most two such intervals have their start outside this arc (they must enter across one of its endpoints); if eta=0 the singleton arc is contained in at most one interval. Starts inside are counted by one-separation of D times their direction vectors, giving at most 1+12 eta D. Thus at most 3+12 eta D surviving paths use any given z.

A one-separated lattice has at most (4L+1)^2<=25 L^2 points in a radius-2L disk by disjoint open half-unit disks. Count all possible z for each of the R lattices and add the discarded families. This proves (1).

## Original optimizer corollary

The previously native-verified original diameter-count theorem (DIAMETER-COUNT.md) gives at least 2D oriented diameters for a triangle-free global optimizer with n>=3. The cyclic endpoint-change argument of DIAMETER-GRAIN-EXCEPTION-BUDGET.md bounds their number by 2t. Hence t>=D. For any unbounded sequence of such optimizers with R bounded and eta=o(1), take L=min(D^(1/3),eta^(-1/3)) (omit the second term when eta=0). Then L->infinity, L^2/D->0, eta L^2->0. Equation (1) forces B>=D-o(D). More generally this holds if L->infinity, L<=D, R L^2=o(D) and R eta L^2=o(1).

Thus o(D) bad hull edges and lattice-type changes together with boundedly many increment types and vanishing edge rounding error would imply an exact original unit triangle for sufficiently large optimizers. The hypothesis concerns boundary increments only; it does not require aligned original terminal positions or any injective global chart.

## Limitations and next obligation

The previous interior grain estimates do not give this boundary defect bound. All O(D) original terminals could still meet the discarded set, and the number of distinct grain rotations can grow. The near-perfect face matching, the nonunit matching and the exact universal target are distinct. The new inequality reduces the boundary coherence requirement but does not establish it or shorten a global optimizer. No native acceptance for this note, new minimizer, root proof, or publication is claimed.
