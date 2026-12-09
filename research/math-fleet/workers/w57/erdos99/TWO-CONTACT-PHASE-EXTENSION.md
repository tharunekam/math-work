# Two-contact phase extension and exceptional diameter endpoints

2026-12-09 UTC; w57 generation 3; written mathematics, not independently reviewed or Lean verified. Uses ONE-SIDED-NEAR-PHASE-CYCLIC-CHARGING.md and the original-optimizer diameter count. No claim of an unrestricted Erdős 99 solution.

## Local lemma

Let Lambda be a unit triangular lattice phase, 0 <= e <= 1/32. Suppose distinct sites y,z of a one-separated configuration have distance <= e to Lambda, and another original site x has |x-y|=|x-z|=1. Then dist(x,Lambda) <= 4 sqrt(e). If the two rounded labels have distance strictly below 2, the stronger bound dist(x,Lambda) <= 17 e holds.

Proof. Choose labels a,b of y,z. They are distinct since |y-z|>=1>2e. Write d=|a-b|. Then 1<=d<=2+2e and d^2 is an integer of the form i^2+ij+j^2. This form is 0 or 1 modulo 3, and (2+2e)^2<5, so d^2 belongs to {1,3,4}. The residuals R_a=|x-a|^2-1 and R_b=|x-b|^2-1 satisfy |R_a|,|R_b|<=2e+e^2<=3e by the reverse triangle inequality. Put c=(a+b)/2 and use orthonormal coordinates x-c=(t,s) with first axis parallel to b-a. Subtracting the two residuals gives |t|<=3e/d. Averaging gives

    |t^2+s^2+d^2/4-1|<=3e.

If d=2, the midpoint c is in Lambda: the norm-four lattice vectors are twice the six unit vectors. Indeed (2i+j)^2+3j^2=16 implies j=0,+/-2 (j=+/-1 would require 13 to be a square), giving precisely the stated vectors. Thus |x-c|^2<=3e.

For d^2=1 or 3, let s0=sqrt(1-d^2/4)>=1/2. Both circle intersections c +/- s0 times the second unit axis are in Lambda. For a unit chord this is the elementary triangle construction. For a sqrt(3) chord, rotate or reflect to labels 0 and e1+e2 with e1,e2 unit at angle pi/3; the two intersections are e1,e2. To see this exhausts norm-three vectors, solve (2i+j)^2+3j^2=12 for |j|<=2. Choose the intersection with sign matching s (either sign if s=0). Then

    ||s|-s0| <= |s^2-s0^2|/s0 <= 2(3e+9e^2) <= 7e,
    |t| <= 3e.

Consequently the distance to that lattice site is <=10e (in particular <=17e). For e<=1/32, 10e<=4 sqrt(e). At e=0 the same identities give exact membership. This proves the lemma, with 10e actually sufficient in the nontangent case.

## Original diameter-endpoint consequence

Suppose an original triangle-free global optimizer has diameter D>=160. Cover some of its original sites by e-neighborhoods of k unit triangular lattice phases, with e<=1/256 (so 4 sqrt(e)<=1/4). Let H be the set of ORIGINAL diameter endpoints and H_far those farther than 4 sqrt(e) from every phase. The original chord count and planar diameter-graph bound give |H|>=D. Applying the previous one-sided cyclic charging result at radius 4 sqrt(e) gives

    |H_far| >= D - (56*pi+48) k D max(D^(-1/3), 2 e^(1/4)).

Every endpoint in H_far has at most one exact unit neighbor from each original e-neighborhood, by the local lemma. In particular it has at most k such neighbors in the union (even for overlapping neighborhoods). For fixed k,K and e<=K/D, all but O(D^(3/4)) of the required D endpoints can therefore be forced outside the larger neighborhoods, and each of these has at most k original exact unit contacts to the original smaller neighborhoods. More precisely the LOWER bound is D-O(D^(3/4)); the total number of endpoints can exceed D.

For k=1 let X be the original sites outside the smaller neighborhood. If L is the number of H_far endpoints with original unit degree <=1, at least |H_far|-L distinct vertices of the induced exact unit graph on X have positive degree. A maximal matching in this graph has size >= (|H_far|-L)/10: original triangle-free unit degree is <=5, since successive unit neighbor directions are separated strictly by more than pi/3. Each matching edge's two closed neighborhoods contain at most 10 vertices (the endpoints belong to both closed neighborhoods); maximality covers every positive-degree vertex by these neighborhoods. Hence many nonleaf far diameter endpoints force linearly many disjoint EXCEPTION-EXCEPTION EXACT UNIT edges, not the nonunit matching of the earlier arithmetic lemma. This consequence concerns the original configuration throughout.

## Gap

The lemma supplies a boundary-contact propagation constraint on near phase alignment, not a proof of phase alignment, a bound on L, or a diameter-shortening deformation. In particular a regular ring of off-phase sites is not excluded. A promising next step is to combine these exceptional-exception contact edges with the original terminal skeleton and a strict annular replacement; do not treat the linear number of exceptions as a contradiction on its own.
