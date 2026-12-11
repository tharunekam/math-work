# Uniform original diameter-vector localization and flat-strip edge bound

2026-12-11 UTC; w57 generation 3. Written proof, not independently reviewed or Lean-checked. Inputs: DIAMETER-STAR-CUBIC-BUDGET.md (original global optimizer support estimates and Fourier energy); DIAMETER-COUNT.md (original oriented diameter displacement separation); FLAT-STRIP-TERMINAL-BOUND.md at a281e8a7bcd8ab0dbdf9f443124dae1c5fa87548. This improves the terminal count to an incident EDGE count, which does not follow from counting terminal sites alone.

Let D>=1600, K=conv(A) of an ORIGINAL global optimizer, center as in the first-harmonic support estimate, h its support function, E=integral_0^{2pi} (h')^2. The earlier derivation gives
    D/2-1-6 sqrt(D)<=h<=R_+=D/2+6 sqrt(D)<=D,
    E<=4 pi D/3.
At ordinary points h''=-h, and at edge normals h' jumps upward by the corresponding edge length. Thus on the real periodic lift, for differentiable endpoints s<t,
    h'(t)-h'(s)>=-R_+*(t-s).
Also |h'|<=R_+, since on each differentiability interval h'=p dot u' for a hull vertex p in the centered enclosing disk.

## 1. Upgrading the L2 energy to a uniform derivative bound

If h'(s)=M>0 at a differentiable point, then for almost every t in [s,s+M/(2R_+)] one has h'(t)>=M/2. If h'(s)=-M<0, use the backward interval [s-M/(2R_+),s], obtaining h'(t)<=-M/2. These intervals have length at most 1/2, so their energy is at most the full periodic E. It follows that
    |h'(s)|^3 <= 8 R_+ E <= (32 pi/3) D^2,
    |h'(s)| <= 4 D^(2/3).
This estimate holds at every ordinary point and by one-sided limits at edge normals. No second derivative regularity across edges is assumed. It is a direct consequence of genuine global optimality via the Fourier energy. The exponent 2/3 is stronger than the O(D^(3/4)) bound obtainable by converting only the earlier radial annulus to an angle bound.

For any oriented ORIGINAL diameter (p,q), put v=p-q=D u. The strict exposing inequality
    2v dot (x-p) <= -|x-p|^2<0  (x in A, x!=p)
makes p the unique support point at u; its support direction is in an open vertex cone. In particular p=h(u)u+h'(u)Ju. Hence
    |v-2p| <= |D-2h(u)|+2|h'(u)|
            <= 2+12 sqrt(D)+8 D^(2/3)
            <= 22 D^(2/3).
Equivalently all original diameter midpoints (p+q)/2 lie in the centered disk of radius 11 D^(2/3), and the outgoing diameter displacement of p is within 22 D^(2/3) of 2p. This is uniform over all original diameter edges, not just a pruned critical subset.

## 2. Quantitative localization of diameter EDGE counts

If a set S of original terminal sites has diameter at most r, fix p0 in S. Every oriented diameter starting in S has displacement in the disk centered at 2p0 with radius rho=2r+22 D^(2/3). Any two different oriented diameters have displacement distance at least one: write their vectors v,w and midpoints a,b. The cross displacements (v+w)/2 +/- (a-b) have norms <=D, so |a-b|<=|v-w|/2. Both corresponding endpoint distances are therefore <=|v-w|. Different ordered pairs have at least one distinct endpoint, which is one-separated. This also proves injectivity of oriented displacements.

All displacement vectors lie on the radius-D circle. A disk of radius rho<D intersects that circle in at most one arc of length <=2D arcsin(rho/D)<=pi*rho (or is empty or a singleton). For example if its center has distance d>0 from the origin, the arc is defined by cos(theta)>=(D^2+d^2-rho^2)/(2Dd); its half-angle is <=arcsin(rho/D) by the AM-GM inequality in d and (D^2-rho^2)/d. For rho>=D, the entire circle length 2pi D<=2pi rho is a sufficient upper bound. Consecutive displacement vectors have arclength gaps at least one. Thus the number of oriented diameters starting in S is at most 1+2pi*(2r+22 D^(2/3)). Each unordered original diameter touching S is represented by at least one such orientation. This gives the same upper bound for incident unordered diameter edges, without a degree multiplication or graph-theoretic sparsity hypothesis.

## 3. Flat-strip corollary

As in FLAT-STRIP-TERMINAL-BOUND.md, if area(K)>h0*D, the original boundary sites in a strip of width h0 are contained in at most two connected arcs of diameter at most
    T=[16D*(delta*(pi D/2+1)+h0 D)]^(1/3).
Apply part 2 to each arc's original terminal subset, using r=T. The number of original unordered diameter edges with at least one endpoint in the strip is at most
    2 + 4 pi*(2T+22 D^(2/3)).
For fixed h0 this is O_h0(D^(2/3)), uniformly in strip location and orientation. For J=o(D^(1/3)) strips of a uniformly bounded width, their union touches only o(D) ORIGINAL diameter edges. For even one strip of width h0=o(D), T=o(D) and the conclusion is again o(D). The area condition holds eventually by the prior area lower bound.

If the original optimizer is triangle-free, the pinned original chord count supplies at least D diameter edges. Removing all sites in a fixed number of bounded-width straight strips therefore leaves at least D-o(D) original diameter edges intact. This is stronger than saying those strips contain sublinearly many terminals, since single terminal degrees may grow. In particular, deleting the narrow flat supporting chains of a bounded number of macroscopic cage fans cannot alone eliminate the original diameter constraint graph. Additional global exchanges or simultaneous deformation must handle the remaining edges. This is NOT a bound on the different near-nonunit matching edges and does not prove the unrestricted exact triangle statement.

Verification scope: complete ordinary mathematical argument using the cited previous support energy and Oler input; no new native acceptance or independent review. 
