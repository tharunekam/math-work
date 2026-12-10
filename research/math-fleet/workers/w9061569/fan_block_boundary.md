# Exact fan-block leave matchings and exclusion of the square-shift boundary (G21)

Continuation of hub_fan.md and heavy_neighborhood.md, not a replay of paired_leave_bound.py or W103's rounded cuts. All asymptotic constants below may depend on the fixed shift r, never on q. No universal H2 order exclusion is claimed.

## Fan-block lemma (arbitrary simple C4-free graphs)

Let h have p>=2 distinct odd-degree vertices x_i with L(x_i)={h}, where L denotes zero codegree on distinct vertices. By odd-neighborhood matching, each x_i is adjacent h. Define B_i=N(x_i) minus {h}. The B_i are disjoint (two x_i already share h), avoid h and N(h) (x_i,h have no common neighbor), and induce internal perfect matchings (h is the only unmatched neighbor of x_i). Every vertex outside {h} union N(h) has exactly one neighbor in each B_j: it has exactly one common neighbor with x_j, and this neighbor cannot be h. Thus between any two B_i,B_j the original edges are a perfect matching; all |B_i|=B, all d(x_i)=B+1.

For u in B_i, its only neighbor in N(h) is x_i, and it is not adjacent h. For j != i, each of its d(u)-1 other neighbors is outside {h} union N(h) and has exactly one neighbor in B_j. These endpoints are distinct by C4-freeness; x_i has none in B_j. Hence exactly B+1-d(u) vertices of B_j are leave neighbors of u. There are no leave edges within B_i since its vertices share x_i. In particular, if all fan leaves have original degree q+1 and the graph has degrees q,q+1, every cross-block leave is a perfect matching between the degree-q subsets. No degree-(q+1) vertex in the union B(h) has any leave neighbor in B(h). This statement applies to genuine graphs, not just a relaxed Gram matrix.

## Boundary exclusion

Fix r>=4 divisible by 4, t=r^2, b=t-r, and s=t+tb+b/2+1. (This is precisely the formerly unresolved Q=0 boundary of heavy_neighborhood.md, not the previously excluded j<r/4 range.) Consider even q tending to infinity, order N=q^2+q+1-t, degrees q on C and q+1 on O, |C|=(t+1)(q-t)+s. Assume witnesses exist for unbounded q.

Use the already established surplus dichotomy and heavy-neighborhood ledger. Write z=A1_C-(t+1)1_O, v the unique heavy vertex, H=N(v) subset C, m=|H|=q+1-I where I=1_C(v), a=2e_G(H)<=m, and U=C minus (H union {v}). Then z_v=q+O(1), every other z=O(1), R=sum_{O minus {v}} z=O(1), e_O=O(1), ell=|L(v) intersect O|=O(1). Moreover sum_H z=t m+O(1), and the nonnegative split-line defect bounds the number of U vertices with z not in {b,b+1} by O(1). Only O(1) H vertices have z!=t: negative deviations have bounded absolute sum by the defect, and their signed sum is O(1). These facts hold in both heavy types and both matching branches.

Let J_h={x in O minus {v}: z_x=0, L(x)={h}} for h in H. Each such x is adjacent h and has exactly one H-neighbor. The C-row identity from hub_fan.md is
  (Az)_y=s-t^2-1+t z_y+|L(y) intersect O|  (y in C).
Since h in H receives the heavy contribution z_v=q+O(1), this implies |L(h) intersect O|>=q-O(1), for every h (matched or unmatched). Positive light O vertices have aggregate leave degree <=2R=O(1), and the heavy vertex contributes at most one at each h. Therefore |J_h|>=q-O(1) uniformly. In particular p>=2 for large q. The J_h are disjoint. Write J=union J_h and E=O minus J. Then |E|=O(q), since m=q+O(1), |J|>=q^2-O(q), and |O|=q^2+O(q).

### Concentration of outside leave incidences

For any y in U, (Az)_y=O(1): y has no heavy neighbor, its C-neighbor count z_y is bounded, all light C surpluses bounded, and its light O neighbor surplus sum <=R. Thus |L(y) intersect O|=O(1) uniformly by the C-row identity.

Take a zero-surplus light O vertex x with unique leave neighbor y in U. For each h in H, at most one of x,y belongs to B(h)=union_{j in J_h}(N(j) minus {h}), by the fan-block lemma (x has degree q+1). Each endpoint has at most one neighbor in each J_h because those vertices share h. Since neither endpoint is h, its membership in B(h) is exactly equivalent to adjacency to some member of J_h. Consequently d_J(x)+d_J(y)<=m. Both endpoints have d_O>=q-O(1) (their C-neighbor counts are bounded), giving d_E(x)+d_E(y)>=q-O(1). One endpoint has d_E>=q/3 for sufficiently large q. By unique codegrees,
  sum_w binom(d_E(w),2) <= binom(|E|,2)=O(q^2).
Only O(1) vertices have d_E>=q/3. Each such O endpoint x contributes at most one of the considered leave edges, and each such U endpoint y contributes only O(1) by the preceding C-row bound. Hence only O(1) such leave edges exist. The other U-O leave edges have positive light O endpoints (aggregate leave degree O(1)) or the heavy O endpoint (ell=O(1)). We conclude
  sum_{y in U}|L(y) intersect O|=O(1).                       (1)
This strengthens the previously available O(q) bound to O(1), without prescribing a matching branch.

### Cross-class reciprocity contradiction

Let U_0,U_1 be the subsets of U with z=b,b+1. We have
  |U|=t q+O(1),
  sum_U z=(s-t-1)q+O(1)=(tb+b/2)q+O(1),
  |U_1|=(b/2)q+O(1), |U_0|=(t-b/2)q+O(1).
Here sum z=sq+O(1), heavy z=q+O(1), sum_H z=tq+O(1), and light O mass O(1); exceptions contribute O(1).

For all but O(1) vertices y in U, y is in U_0 or U_1, has no exceptional C neighbor and no positive-surplus light O neighbor, and has |L(y) intersect O|=0. Indeed each of the O(1) exceptional light C vertices has O(1) C neighbors, the positive light O vertices have aggregate C degree O(1), and (1) bounds leave exceptions. The heavy vertex has no U-neighbor. Set eta_y=|N(y) intersect H| in {0,1} by C4-freeness with v, and n_1(y)=|N(y) intersect U_1|. For such a generic y in U_j, j=0,1, the C-row identity becomes
  b(b+j)+r eta_y+n_1(y)=s-t^2-1+t(b+j),
so
  n_1(y)=b/2+r j-r eta_y.
For generic y in U_0 this counts edges to U_1; for generic y in U_1 the edges to U_0 number b/2+1-r+(r-1)eta_y. Exceptions affect the sums by O(1) since light C-neighbor counts are bounded.

Write H_j=sum_{y in U_j} eta_y, Htot=e_G(H,U). Then Htot=H_0+H_1+O(1). Counting U_0-U_1 edges in both directions yields
  H_1=(b/2+1-r)|U_1|-(b/2)|U_0|+r Htot+O(1).
Also Htot=sum_H z-I m-a >= (t-2)q-O(1), since a<=m and I<=1. Substitute the sizes:
  H_1 >= (b/2+t-2r)q-O(1),
while H_1<=|U_1|=(b/2)q+O(1). Since t=r^2>2r this is impossible as q tends to infinity.

Thus for each fixed r>=4 divisible by four, the boundary s=t+tb+b/2+1 is excluded for all sufficiently large even q. This improves the preceding contiguous conditional edge upper bound by one more edge at every such square shift. No explicit uniform q threshold is asserted here (unlike the strict negative-Q theorem); the proof is fixed-shift asymptotic. For r=4, t=16, b=12, s=215. Both heavy types and matching branches are covered. The argument concerns actual near-projective minimum-degree graphs and not all degree histograms, the regular case, or the exact H2 root. External novelty beyond the inspected worker record is not claimed.
