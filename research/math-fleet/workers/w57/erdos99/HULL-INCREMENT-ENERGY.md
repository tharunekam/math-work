# Boundary increment energy, without uniform rounding error

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205. Written mathematics, not independently reviewed or Lean verified. Extends HULL-LOCAL-INCREMENT-TERMINAL-BOUND.md, using its convex-normal ordering and the original diameter-vector separation from ONE-SIDED-NEAR-PHASE-DIAMETER-ENDPOINTS.md. The conclusion is a necessary condition on original optimizers, not a root proof.

## Finite energy inequality

Let A be a finite one-separated planar set of diameter D>=1 with nondegenerate convex hull, and t its distinct diameter endpoints. Subdivide the convex boundary at every original boundary site. Give each directed boundary edge e either a bad mark or a type among R>=1 one-separated rank-two untranslated lattices, and choose z_e in its assigned lattice. There is NO uniform bound on |e-z_e|. Define the total nonbad rounding energy E=sum_nonbad |e-z_e| (an L1 error). Cut the boundary into the t successive terminal-to-terminal paths. Let B count paths with a bad edge or more than one lattice type. For every L>=1,

    K=R(2L+2)^2,
    t <= B + 4 + pi D/L + 2E + 3K + sqrt(4 pi D K E).      (1)

The count K can be replaced by the actual number of distinct (type, nonzero increment) pairs of norm <=L+1/2, or any upper bound on that number. Neither global label injectivity nor positional coherence, matching grain translations, or a common maximal pointwise error is assumed.

Proof. If t<=2 the bound is immediate. Choose one diameter partner for each terminal p and let phi_p be the argument of the exposing vector p-q(p), of norm D. These vectors are one-separated (the two crossed-distance inequalities give |p-r|<=|(p-q(p))-(r-q(r))| for different p,r). Their circular order is the convex boundary order, and their successive angular distances sum to 2pi. In particular the circular distance between distinct phi_p is at least 1/D. Discard the at most four paths whose angular gap exceeds pi/2, the B defective paths, and paths of length greater than L (at most pi D/L, by convex perimeter <=pi D). Let E_i be the sum of the errors on any surviving path i. Paths with E_i>=1/2 number at most 2E, since the paths are edge-disjoint. Discard these too.

For each remaining path p to r write d_i=r-p, z_i=sum z_e. Then |d_i|>=1, |d_i-z_i|<=E_i<1/2, so z_i is nonzero and |z_i|<=L+1/2. In a one-separated lattice, the open half-unit disks about the possible z_i lie in the radius-(L+1) disk and are disjoint. Thus there are at most (2L+2)^2 such vectors per type. The strict exposing inequalities at p,r place arg d_i in the open interval I_i from phi_p+pi/2 to phi_r+pi/2, with width the (retained) positive angular gap <=pi/2. For clarity, (p-q(p)) dot d_i<0 and (r-q(r)) dot d_i>0, and the intersection of these two open half-circle conditions is exactly that open interval. The I_i have disjoint interiors and their starts are 1/D-separated.

For nonzero vectors d,z, the distance of their normalized unit vectors is <=2|d-z|/|d| by adding and subtracting z/|d|. The smaller angle between them is at most pi/2 times that unit-vector distance (sin concavity on [0,pi/2]). Hence arg z_i is within pi E_i of some point in I_i. For one fixed type and one fixed increment z, the number of its paths with E_i<=x is at most 3+2pi D x, for all x>=0. Indeed if x<1 the arc of directions within pi x of arg z has length 2pi x. The I_i intersecting that closed arc either start inside the arc (at most 1+2pi D x by angular separation) or cross its endpoints (at most two, by disjoint interiors; the bound also covers a singleton arc). If x>=1 the whole circle has at most 2pi D+1 starts, which is below the same bound. This counts even paths with different translations.

Let m_z be the number of remaining paths in this type-increment group. For each x>=0 at least max(0,m_z-3-2pi D x) of its errors exceed x. Integrating the finite counting function (equivalently summing lengths of intervals [0,E_i)) gives

    sum_group E_i >= (max(0,m_z-3))^2/(4pi D).             (2)

Thus sum_z (max(0,m_z-3))^2 <= 4pi D E. The number of groups is <=K. Cauchy-Schwarz implies their total number of paths is at most 3K+sqrt(4pi D K E). Add the discarded paths to obtain (1).

## Consequence for original optimizers

The previous native-verified original diameter-count theorem yields at least D distinct unordered diameters in an original triangle-free global optimizer (n>=3), and cyclic endpoint contiguity gives at least D distinct terminal sites. Suppose D>=28000R, B<=D/4. Then necessarily

    E > D/(1000000 R).                                  (3)

Indeed take L=16, K=1156R. If E<=D/(1000000R), then 3K<=D/8, sqrt(4pi D K E)<D/8 (use pi<22/7), pi D/16<D/5, 2E<=D/100000, and 4<=D/1000. The right side of (1) is strictly less than D, a contradiction. This is a positive linear boundary cost for any bounded number of lattice increment types, even if a small number of edges have arbitrarily large errors. No claim that the entire original strain budget is smaller than this cost is made.

More generally for an unbounded sequence, if B=o(D), R=o(D), and R E=o(D), choose L tending to infinity slowly enough that R L^2=o(D) and R E L^2=o(D). Since K<=16 R L^2 for L>=1, every term of (1) is o(D), contradicting t>=D. This is a weaker rounding hypothesis than uniform vanishing error with bounded R, and allows growing R subject to the stated product restrictions. In particular bounded R, B=o(D) and total error E=o(D) suffice to force an original exact triangle. The same conclusion follows from total squared rounding error o(D) for bounded R, by Cauchy-Schwarz and the <=pi D hull-edge count. The energy formulation allows an o(D) collection of high-error edges without imposing a uniform pointwise accuracy.

## Gap

The previous Delaunay strain/phase bounds give O(D) bulk strain and permit O(D) exceptional boundary sites, and do not yet prove E=o(D) or B=o(D). The new estimate isolates the needed aggregate boundary control; it neither rules out a positive-density original nonunit matching nor establishes a diameter-shortening deformation on its own. No change to any canonical proof or accepted verification is claimed.
