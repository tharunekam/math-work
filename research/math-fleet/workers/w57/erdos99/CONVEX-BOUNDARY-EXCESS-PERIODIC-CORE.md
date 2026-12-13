# Convex boundary excess and coherent periodic cores

2026-12-13 UTC; supporting w57 generation 5, run w57-erdos99-20261205. Written mathematics only; no new Lean acceptance or independent review. Inputs: PERIODIC-MOTIF-DIAMETER-COMPARISON.md (equation (5)), ROBUST-RING-COMPARISON.md and the positive disk surplus quoted there. The point is to dispense with circular shell geometry entirely, permit arbitrary collinear boundary sites, and quantify the total excess length of the original boundary. This is a global comparison, not a local-jamming criterion.

## 1. Convex polygon collar shielding

Let A be a finite one-separated planar set of diameter D, with nondegenerate convex hull K. List ALL original boundary sites cyclically (including collinear sites on a side), let b0 be their number, let l_i >= 1 be the lengths of consecutive segments, and put P=sum l_i, E=P-b0 >=0. Fix 0 <= eta <= 1/4. Call segments with l_i>1+eta bad and let B=sum_bad l_i. Put delta=sqrt(3)/2 and r=sqrt(1-(1+eta)^2/4). Then r>=delta-eta/2: squaring the two positive sides reduces to eta*(delta-1/2-eta/2)>=0.

Every original nonboundary site either lies in the closed erosion K_r={x:x+B(0,r) subset K} or lies in an inward rectangle of height r based on a bad segment.

Indeed for x in int K, choose a supporting edge line with minimum perpendicular slack t. The disk of radius t about x lies inside all the defining halfplanes of K. Its perpendicular foot y on the minimizing line therefore lies on the closed edge of K (including when multiple lines minimize). Locate y on a consecutive original boundary segment of this edge. If t<r and the segment is good, at least one endpoint has distance from x at most sqrt(t^2+l_i^2/4)<1, contradicting original separation. Otherwise x lies in the indicated rectangle. This also handles collinear subdivisions and ties. No near-circularity or angular uniformity assumption is used.

There are fewer than 6 B nonboundary sites outside K_r if B>0, and none if B=0. Assign each such site to one bad segment. Its disjoint open half-unit disk lies in that rectangle expanded by 1/2 in each coordinate, whose area is (l_i+1)(r+1)<=4 l_i since l_i>=1 and r<=1. Comparing disk areas gives count <=16 B/pi<6 B. The disks assigned to a segment are disjoint by separation; summing does not require rectangles for different segments to be disjoint.

If K_r is nonempty, diam(K_r)<=D-2r: extend any distinct pair of centers by r in opposite directions along their joining line; the extended pair is in K. If K_r is empty there are no deep sites. For a singleton erosion D>=2r follows from its included disk.

## 2. Periodic core comparison without a circular shell

Suppose all but q of the original deep sites in K_r can be given distinct labels in a one-separated periodic packing with period lattice of covolume s, shortest period length lambda, transverse row spacing h=s/lambda and motif density rho<=1/delta. Require just that the diameter of the label set is <=D-2r+2eps, with 0<=eps<=1/4. For instance labels within eps of the original sites satisfy this, and are automatically distinct by original separation. More general diameter-nonincreasing labelings with additive 2eps also qualify. There is no claim that label sites are original sites.

Let d=D-2r+2eps, D>=160, s<=d/4. The earlier arbitrary-diameter periodic count (PERIODIC-MOTIF-DIAMETER-COMPARISON.md, (5)) gives, for an absolute constant C,

  n <= b0 + 6 B + q + rho*pi*d^2/4 + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2)).

Write kappa=pi/(4 delta), Delta_P=pi D-P>=0. Since r>=delta-eta/2, d<=D-2delta+eta+2eps; a=2delta-eta-2eps is positive and <=2delta. Thus kappa*d^2 <= kappa*D^2-pi*D+2*kappa*(eta+2eps)*D+3*kappa. Substituting b0=P-E yields

  n <= kappa D^2 + 2 kappa (eta+2eps) D + 6 B + q + 3 kappa
       + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2))
       - Delta_P - E - (1/delta-rho)*pi*d^2/4.                  (1)

The negative terms are all genuine savings and can be retained. The cancellation of the linear shell cost follows from 4*kappa*delta=pi, not from the shell being circular.

If eta>0, B <= (1+eta) E/eta, because l_i-1 > eta*l_i/(1+eta) on each bad segment. In the range E/D<=1/16 choose eta=sqrt(E/D) if E>0, and eta=0 if E=0 (then B=0). For E>0 we have eta<=1/4 and

  2*kappa*eta*D + 6 B <= (2*kappa+15/2)*sqrt(D E) < 10 sqrt(D E),

using kappa<1. Thus (1) implies the convenient uniform bound

  n <= kappa D^2 + 10 sqrt(D E) + 4 kappa eps D + q + 3 kappa
       + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2))
       - Delta_P - E - (1/delta-rho)*pi*d^2/4.                  (2)

The label hypothesis must hold for the chosen erosion (or for all nonboundary sites, a sufficient stronger hypothesis). No choice of eta is allowed to silently discard unlabeled deep sites.

## 3. Genuine global optimality and strict shortening

Invoke the external positive disk surplus used in GLOBAL-COMPARISON.md (Jeong, December 3 2026, Theorem 1, eq. (8), gamma=73/10000): for every diameter z>=400000 there exists a one-separated disk packing of cardinality at least kappa*z^2+gamma*z. Its consequence for a globally optimal original A with D>400000 is n>=kappa D^2+gamma D+1, by taking z<D approaching D and noting each disk packing has <=n-1 sites (otherwise choose n and normalize to attained separation 1).

For an unbounded sequence of original optimizers with E=o(D), eps=o(1), q=o(D), s=o(D^(1/2)) and h=o(D^(1/3)), the error in (2) is o(D), a contradiction. In particular one may replace the last two assumptions by two independent period lengths <=H=o(D^(1/4)), as shown in the prior periodic comparison. This excludes arbitrary convex short-sided shells with coherent periodic deep cores, including shells whose radial deviations are large. There is no bound on the number of shell sites beyond the original perimeter bound.

More quantitatively if eps=o(1), q=o(D), and the two period conditions hold uniformly for the chosen erosions, then along original optimizers liminf E/D >= (gamma/10)^2 = 0.0000005329: if E/D>1/16 it already exceeds this value, and otherwise divide (2) by D after dropping nonpositive terms. In the same regime, if E=o(D), for all sufficiently large D the disk packing of diameter D-1/1000 contains more than n sites, since gamma-2*kappa/1000>0. Select exactly n sites and normalize to get a strictly smaller diameter. This is actual global shortening, not an alternative optimizer of equal diameter.

The earlier near-unit triangle and high-denominator matching results do not imply either E=o(D) or coherent periodic labels for the deep core. The joint ring/rhombic countermodel meets the shell/label hypotheses but fails global optimality, as it must. General nonperiodic cores and long boundary gap budgets remain open; no exact original unit triangle is established.

External prerequisites: prior written periodic count (Pick, signed isoperimetric inequality, Thue); cited Jeong disk construction. Neither is newly kernel-replayed here. The new collar geometry and algebra are elementary and independently separable from the prior periodic count.
