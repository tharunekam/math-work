# Near-edge blocker expansion and pair-to-triangle exchanges

2026-12-10 UTC, w57 generation 3. Written mathematics only; not independently reviewed or Lean-verified. The following are two independent necessary conditions on ORIGINAL global optimizers. They apply directly to any disjoint matching of nonunit near edges, rather than assuming a common lattice phase.

## Setup

Let A be a one-separated n-point global diameter minimizer, D >= 160, K=conv(A), C any vertex cover of the original diameter graph, c=|C|, S=A minus C. K has nonempty interior in the statements below. Let M be a matching of original pairs with distances d in [1,21/20]; the previously proved near-edge matching with upper bound 1+8/D is of this form. Every one-separated set of c additional sites in int(K) separated from S would give a strict same-cardinality diameter improvement. More generally, any insertion of k additional sites after extra deletion of j retained sites, with k-j >= c, does the same: all unchanged pairs have distance <D and all pairs involving an interior insertion have distance <D, by strict extension within K and diam(K)=D. Select n sites if necessary and scale down to attained minimum distance one.

## 1. Two-sided blocking of original near edges

For an edge e={p,q} contained in S, let m=(p+q)/2, let v=(q-p)/d and let w be a perpendicular unit vector. Define its two unit-circle intersections a_e^+ = m+h w, a_e^- = m-h w, h=sqrt(1-d^2/4). Both are at distance one from p and q. Call an apex eligible if it belongs to int(K) and is at least one from every site of S.

At most 11(c-1) edges in M contained in S can have even one eligible apex. To prove this choose one eligible apex for each such edge, with multiplicities if apices coincide. Take a maximal one-separated subset X of the finite distinct chosen apex locations. By the global insertion argument |X|<=c-1. Assign each labeled chosen apex to some x in X at distance <1 (including equal locations), by maximality. For any edge assigned to x, both its endpoints are in S, and have distances from x in [1,2), by eligibility of x and the triangle inequality. The endpoints of all assigned edges are distinct. Their open half-unit disks are disjoint and lie in the annulus of inner radius 1/2 and outer radius r<5/2 about x: take r equal to the maximum of their distances plus 1/2. The area is strictly below 6*pi, so the number of endpoints is strictly below 24 and even. There are at most 11 edges assigned to x. Sum over X. No generic-position or uniqueness of apex assumption is used.

Suppose now an edge e lies in S and both its apices lie in int(K), but neither is eligible. There must be a retained blocker strictly within distance one of each apex. These two blockers lie strictly on opposite sides of the line pq. In coordinates p=(-d/2,0), q=(d/2,0), a+=(0,h), if a blocker z=(x,y) had y<=0, then |z-a+|^2<1 implies x^2+y^2<1-h^2+2hy<=d^2/4. Its squared distance to the nearer endpoint is x^2+y^2+d^2/4-d|x|<d^2/2<1, contradicting one-separation. Reflect for the negative apex. Both blockers are different from p,q and have distance strictly below two to both endpoints. In particular the blockers are distinct.

For a matching of t edges, at most c edges hit C. At most 12D+9 edges have an endpoint within distance one of the hull boundary: count these endpoints by disjoint half-unit disks in the 3/2-neighborhood of the closed polygonal boundary, of area at most 3 P(K)+9*pi/4 by the segment-capsule union bound. Divide by pi/4 and use P(K)<=pi D (Cauchy width formula). The segment-capsule estimate follows by starting with one disk and adjoining segment capsules, each adding at most twice the radius times the segment length. Every other edge has both apices in int(K), since each apex is one unit from an endpoint with boundary distance >1.

Consequently at least

    t - c - (12D+9) - 11(c-1) = t - 12c - 12D + 2

edges of M have two distinct opposite-side retained blockers of their unit-circle intersections. A negative bound is vacuous. Choosing a minimum diameter cover gives c<=1+floor(pi D/2) by FREE-SITE-EXCHANGES.md. Therefore for the original >n/19 nonunit near matching, all but O(D) of those matched edges must be two-sided blocked. This is an original-label necessary condition, not an assertion of new unit contacts.

## 2. Hall-type blocker expansion for pair-to-triangle replacement

For any edge e={p,q} of M contained in S, use the same midpoint m, tangent v, perpendicular w. Its two EXACT unit triangle trial sets are

    T_e^+ = {m-v/2, m+v/2, m+sqrt(3) w/2},
    T_e^- = {m-v/2, m+v/2, m-sqrt(3) w/2}.

They replace the two old endpoints by three trial sites, all within sqrt(3)/2 of m. They are unit triangles whether d=1 or d>1; no assertion is made that their vertices were old sites. Keep only trial choices contained in int(K). (For example both are interior if one endpoint has boundary distance > 7/5, because d/2+sqrt(3)/2<7/5.)

For any submatching J with distinct midpoints separated by at least R=1+sqrt(3), choose one such trial for each e in J. Let E(J) be the union of the old endpoints of J, and B(J) the set of sites in S minus E(J) strictly within distance one of at least one trial site. The trials are mutually one-separated across different edges by the midpoint distance and the triangle inequality; each individual trial is a unit triangle. Remove E(J) and B(J), in addition to C, and insert all trial sets. The cardinality is n-c+|J|-|B(J)| and the separation remains at least one. Genuine global optimality therefore forces

    |B(J)| >= |J|-c+1.                                      (1)

This holds for every separated submatching and every choice of trial side, without assuming the blockers are distinct for different trials. The removal includes the endpoints of all chosen edges; blockers that were already removed are not counted twice. The inserted sites are separated from retained sites and from each other, hence distinct. This is a direct strict-diameter contradiction if (1) fails.

Any submatching F of M admits a submatching J of size >= |F|/28 with midpoint distances >=R. Greedily select one midpoint and discard all remaining midpoints at distance <R, including the selected one. The distinct endpoints of all discarded pairs lie within R+21/40 of that selected midpoint. Disjoint open half-unit disks around these endpoints are inside a disk of radius R+21/40+1/2 < 151/40, using sqrt(3)<7/4. The endpoint count is <4*(151/40)^2=22801/400<58. It is even, so at most 56 endpoints or 28 pairs are discarded per selected pair. Sum over the greedy choices. The argument handles coincident midpoints too.

In particular, suppose F consists of retained matching edges each with some interior trial whose retained blockers outside its two endpoints belong to a common exceptional set Z subset S. Select the trial side for each e before the greedy selection. Then B(J) subset Z, even when Z meets E(J), and (1) yields

    |F| <= 28 (|Z|+c-1).                                    (2)

Thus more than 28(c-1) clean matched pairs (Z empty) are impossible. For a positive-density original near-edge matching, the obstruction cannot be confined to o(n) common exceptional sites: c=O(D), n>=pi D^2/(2 sqrt(3))+1, hence c=o(n). More quantitatively any family of t' edges with such trials requires |Z| >= t'/28-c+1. This is a lower bound on the *distinct retained blockers*, not a sum counting blockers with multiplicity.

## Verification and remaining gap

All geometric inequalities above are elementary; the constants were checked by Python fractions:
```python
from fractions import Fraction as F
s=F(21,20)
assert s*s<2
assert 4*(1+F(7,4)+s/2+F(1,2))**2==F(22801,400)<58
assert F(7,4)**2>3
assert 1+F(8,160)==s
```
Also d/2+sqrt(3)/2 < 21/40+7/8 = 7/5. No native proof or independent review is claimed. The two-sided witnesses can be dense and may themselves be nearby nonunit pairs; (1) does not yet exclude a dense interior blocker expansion. Neither result proves the original exact triangle or contradicts the nonunit near matching in general. The strict exchange, when triggered, disproves optimality of that original configuration rather than merely creating another minimizer with an exact triangle.
