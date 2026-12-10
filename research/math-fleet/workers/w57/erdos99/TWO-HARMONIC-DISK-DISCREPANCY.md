# Two-harmonic disk discrepancy and buffered original-site exchange

2026-12-10 UTC, w57 generation 3. Written mathematics, not independently reviewed or Lean-verified. Input: FACE-LATTICE-DISCREPANCY-EXCHANGE.md and MACROSCOPIC-OFFCORE-FACE-EXCHANGE.md. This supplies a uniform quantitative discrepancy bound for a specific trial region rather than assuming a lower bound on its Fourier coefficient. No implication from almost-unit edges to an exact original triangle is asserted.

## 1. Disk capacity exceeds its area mean by a square-root term

Let Lambda be the unit triangular lattice, delta=sqrt(3)/2 its cell area, rho=2/sqrt(3) the length of a shortest dual vector xi. For a closed or open disk V of radius R>0, define q(V) as the maximum cardinality of a one-separated subset of V. There is an absolute R0 such that for every R>=R0,

    q(V) >= ceil(pi R^2/delta + sqrt(R)/256).                 (1)

Proof. Center the disk at zero (translation only multiplies Fourier coefficients by a phase). By the earlier periodization argument, q(V)-mu >= |a_V(zeta)| for each nonzero dual vector zeta, where mu=pi R^2/delta and a_V(zeta)=delta^(-1) integral_V exp(-2*pi*i*zeta dot x) dx. Polar integration and the Bessel integral identity give, for k=1,2,

    a_V(k xi) = R/(delta*k*rho) J_1(2*pi*k*rho*R)
              = (R/k) J_1(k x),  x=2*pi*rho*R.

Indeed the angular integral is 2*pi*J_0(2*pi*k*rho*r) and the radial integral uses (t J_1(t))'=t J_0(t). The standard large positive argument asymptotic is
    J_1(t)=sqrt(2/(pi*t)) [cos(t-3*pi/4)+O(1/t)].
Reference: NIST DLMF 10.17.3, https://dlmf.nist.gov/10.17.E3 ; radial identity DLMF 10.22.1, https://dlmf.nist.gov/10.22.E1 . The angular integral is the standard J_0 integral representation.

Write alpha=x-3*pi/4, c=cos(alpha), s=sin(alpha). If |c|>=1/8 then the first cosine already suffices. Otherwise,
    cos(2*x-3*pi/4)
       = cos(2*alpha+3*pi/4)
       = (1-2*c^2-2*c*s)/sqrt(2)
       >= (1-1/32-1/4)/sqrt(2)
       = 23/(32*sqrt(2)) > 1/2.
Thus at least one of the two cosines has modulus >=1/8 at EVERY x. Choose R0 large enough that both asymptotic errors in brackets have modulus <=1/16, uniformly for R>=R0. For the corresponding k,
    |a_V(k xi)| >= (R/k)*sqrt(2/(pi*k*x))/16
                = sqrt(R)/(16*pi*sqrt(rho)*k^(3/2))
                > sqrt(R)/256,
since pi<4, rho<2 and k<=2. The one-frequency discrepancy inequality now gives (1), since q is an integer. The same proof works for any rotated lattice. Only existence of R0 is claimed; no effective threshold is obtained here. This is a packing lower bound, not a formula for the exact maximum.

## 2. Strict original-optimizer comparison on independently buffered disks

Let A be an original one-separated global n-point optimizer, with diameter D and convex hull H of positive area. Let V_i be finitely many disks of radii R_i>=R0 centered at c_i, all contained in int(H), with pairwise disjoint closed buffered disks W_i=closed B(c_i,R_i+1). Let f_i=|A intersect W_i| and let
    l_i=ceil(pi R_i^2/delta+sqrt(R_i)/256).
For any subfamily J, remove the original sites in its W_i, and write B_J for the retained original sites. Let tau_J be the minimum vertex cover size of the ORIGINAL diameter graph induced on B_J. Then necessarily

    sum_(i in J) (l_i-f_i) <= tau_J-1.                     (2)

Proof. For each i in J use (1) to choose l_i trial sites in V_i. Distances to retained sites outside W_i exceed 1 by the reverse triangle inequality; the disjoint buffers separate different trial disks by at least 2. Every trial point lies in int(H), hence has distance strictly below D to every point of H (otherwise the maximum would be at an interior point, impossible for a nonconstant Euclidean distance function). Delete a minimum diameter cover of B_J. The remaining old-old distances are all strictly below D. If the total gain were >=tau_J, select exactly n points from the resulting finite one-separated set, whose diameter is strictly smaller than D. If the exact minimum-distance-one convention is required, scale by the reciprocal of its minimum distance (<=1). Contradiction.

In particular, choosing J to be the positive gains and using the full original diameter-cover number tau gives sum_i max(0,l_i-f_i)<=tau-1. This conclusion holds regardless of how the trial regions are chosen and regardless of any inherited skeleton. It applies to the shielded macroscopic disk from MACROSCOPIC-OFFCORE-FACE-EXCHANGE.md when its buffer stays in that face, but does not require that condition. All old sites in the buffer are counted, not merely those in the trial disk. The cost of this buffer can be of order R_i, larger than the square-root discrepancy term. Even a positive-density matching in that disk has not been shown to make f_i small enough to violate (2). This is a quantitative, genuinely global necessary condition, not a root proof or a proof that a replacement triangle was present in A.
