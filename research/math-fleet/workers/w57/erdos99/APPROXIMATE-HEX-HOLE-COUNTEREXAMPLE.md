# Approximate full hexagonal rings do not certify insertable holes

2026-12-09 UTC. w57 generation 2. Ordinary written counterexample, not Lean-checked. This is a barrier to directly rounding the exact lattice-hole insertion budget, not a counterexample to Erdős 99 or a claim of global optimality.

For 0<e<=1/20, put six sites p_j=(1+(-1)^j e)(cos(j pi/3), sin(j pi/3)), j=0,...,5. They alternate between radii 1+e and 1-e. Every consecutive squared distance is
  (1+e)^2+(1-e)^2-(1+e)(1-e)=1+3e^2.
Two sites separated by two cyclic steps have distance sqrt(3)(1+e) or sqrt(3)(1-e), each greater than sqrt(1+3e^2), and antipodal sites have distance 2. Thus the six-site ring is strictly one-separated. Its contact graph after scaling by 1/sqrt(1+3e^2) is exactly the six-cycle, and it has minimum distance exactly one but no unit triangle. As e decreases to zero, these configurations converge to the exact lattice hexagon.

Yet NO point of the closed convex hull of the unscaled ring is at distance at least one from every p_j. To see this, first consider any point z with t=|z|<=1. Among the three smaller-radius sites, there is one within angle pi/3 of z (at t=0 choose any). Put r=1-e. Its squared distance from z is at most
  t^2 + r^2 - tr.
This convex quadratic in t is bounded on [0,1] by its larger endpoint value. Both r^2 and 1+r^2-r are strictly below 1. Hence the three inward sites alone cover the entire closed unit disk with open unit disks.

For 1<=t<=1+e, choose a site with direction within pi/6 of z, with radius r' in {1-e,1+e}. The squared distance is bounded by
  (t-r')^2+2tr'(1-cos(pi/6))
  <=4e^2+2(1+e)^2(1-sqrt(3)/2)<1.
For the last inequality use sqrt(3)>3/2 and e<=1/20; the right side is at most 1/100+(21/20)^2/2<1. Since the convex hull lies within radius 1+e, this covers every remaining hull point. Scaling down by 1/sqrt(1+3e^2) preserves the strict covering property, since the corresponding distances decrease. Thus even a triangle-free exact-minimum-distance ring with six neighbors arbitrarily close to the ideal lattice positions can have no admissible interior insertion anywhere.

In contrast, at e=0 the origin is admissible and is shielded from off-lattice sites by the exact six-site lattice ring, as in LATTICE-HOLE-INSERTION-BUDGET.md. The difference is essential: the exact insertion property is not open under arbitrarily small perturbations, even ones that preserve minimum distance exactly one and the cyclic unit contact graph after normalization. Any robust extension needs quantitative additional slack, a global adjustment of the rim, or a true replacement argument; merely making the approximation error smaller does not suffice.

No global optimizer claim and no native verification. This example only excludes the direct approximate-full-ring insertion lemma.
