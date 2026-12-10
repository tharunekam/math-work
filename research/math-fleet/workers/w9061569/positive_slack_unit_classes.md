# Positive optimized slack: unit-class quantization and a new infinite family of excluded histograms

Continuation of fan_clique_boundary.md (01222b00dd4c58cd2acbbfe89b1c3dd8180d31a4), optimized_defect.md, and positive_fan_reciprocity.md. W103 attribution preserved. The earlier fan-clique note closes the sole t=28,s=697 equality histogram. This note gives a new obstruction at strictly positive optimized slack, not a reproof of that equality case. All asymptotic constants below depend only on fixed shift and histogram parameters.

**Theorem.** For every fixed integer u>=8, set
    D=u(u-1)+1, t=2D, r=D-u=(u-1)^2,
    b=t-u, s=1+t+tb=t^2-(u-1)t+1.
For all sufficiently large even q there is no simple C4-free graph on q^2+q+1-t vertices with minimum degree q and exactly (t+1)(q-t)+s vertices of degree q. The established degree cap gives degrees q or q+1 (t>=4). Here s is odd and 1<=s<=t^2+1. This histogram passes every previous optimized scalar test *strictly*. Hence the new result improves the contiguous conditional edge bound by one at infinitely many shifts. No universal H2 Ramsey forbidden-order claim.

## 1. General unit-class quantization, without zero slack

Assume a fixed even t>=4, odd 1<=s<=t^2+1 and an unbounded sequence of even q actual two-degree witnesses. Work past the explicit unique-heavy threshold. Notation from positive_fan_reciprocity.md: C,O degree-q and degree-(q+1) sets, v unique heavy vertex, H=N(v) subset C, I=1_C(v), m=|H|=q+1-I, U=C minus (H union {v}), W=O minus {v}, a=2e_G(H), z=A1_C-(t+1)1_O, R=sum_W z, ell=|L(v) intersect O|. L is the zero-codegree leave on distinct vertices. We have |U|=tq+U0 with U0=s-1-t(t+1), all light z uniformly bounded, R=O(q), ell=O(q), H induces a matching, and every vertex other than v has at most one H neighbor. Every y in U has original degree q, no v neighbor, z_y=d_C(y), and total leave degree q-t+z_y.

For h in H, J_h is the set of light high vertices with z=0 and unique leave neighbor h. Such a vertex is adjacent h, has exactly t U-neighbors, and belongs to no other J_h. Write J for their union, E=W minus J. Earlier positive-fan estimates give |E|=O(q), |J_h|<=q+O(1) uniformly, and sum_h ||J_h|-q|=O(q) (use |J|=q^2+O(q), |H|=q+O(1), and the uniform upper bound). All vertices including v have bounded d_U, since v has none. For each h let B_w=N(w) minus {h} for w in J_h and M_h=U minus union B_w. The exact fan-block theorem gives disjoint blocks, each containing t vertices of U, and no two members of one block can have a common leave neighbor in another block. Each y in U has at most one original neighbor in J_h. Therefore
    sum_h |M_h| = m|U| - sum_{w in J} d_U(w)
                = (m-q)|U| + sum_{w outside J} d_U(w) = O(q).
A leave neighbor in H of a U vertex y requires a missing fan. Hence L_UH=O(q). Earlier concentration gives L_UO<=R+ell+E0=O(q), and L_Uv<=|U|. The induced leave B=L[U] has maximum degree q+O(1) and sum_y |d_B(y)-q|=O(q).

Apply the finite wedge-charge and clique-extraction lemmas of fan_clique_boundary.md, now without boundary assumptions. The number of induced leave wedges with nonadjacent endpoints is at most
    binom(M',2)(|U||V minus J|+sum_h |M_h||J_h|)=O(q^2),
where M' uniformly bounds d_U of every original vertex. Here |V minus J|=O(q). Consequently U has a partition into t sets S_i of size q+O(1), with O(q) total crossing leave edges and O(q) missing internal leave edges. The proof uses exactly t closed-neighborhood extraction steps and a bounded remainder. This is a partition of the actual graph, not an assumed quotient.

Call a U vertex bad if it misses more than q/8 internal leave neighbors in its assigned class; there are O(1) bad vertices by the edit bound. Call a fan bad if |M_h|>=q/2; there are O(1) bad fans. Two nonbad vertices in one class have at least 3q/4-O(1) common leave neighbors in that class, so cannot share a block of a nonbad fan. Thus every w in a nonbad fan with no bad U neighbor has exactly one neighbor in each S_i (there are t U-neighbors and t classes). The number of exceptional w is O(q), since a bad fan has O(q) members and a bad U vertex has degree q. This proves approximate unit occupancy for every fixed histogram in the range, irrespective of slack.

### Original quotient and H-incidence quantization

Let C_U=A[U] (not the whole low set). A^2=diag(g-1)+J_all-L, so AL-LA vanishes on pairs of equal original degree, including U x U and H x U. Restriction to U gives
    ||B C_U-C_U B||_1 <= 2 sum_{w outside U} d_U(w) l_U(w)=O(q)
(entrywise l1). For x=1_{S_j}, ||Bx-qx||_1=O(q) by the leave degree and cut budgets. Hence for f=C_U x, bounded and integer-valued, ||Bf-qf||_1=O(q). The Dirichlet identity gives
    sum_{yz in E(B)} (f_y-f_z)^2=O(q)
(unordered edges). In any S_i the most frequent value of f occurs on Omega(q) vertices, since f takes only a bounded number of values. Its product with the number of other values is at most O(q), counting either missing internal leave edges or differing-value leave edges. Thus all but O(1) S_i vertices have the same d_{S_j}=d_ij. Doing this for finitely many i,j yields a nonnegative integral symmetric matrix D=(d_ij): symmetry follows from original edge reciprocity and |S_i|=|S_j|=q+O(1).

For S=S_i let e=e_G(H,S)=sum_{y in S} eta_y, eta_y=d_H(y) in {0,1}. Multiply the H x U commutator by 1_S. The terms A[H,H]L[H,U]1_S and L[H,U]C_U 1_S have l1 norm O(q) because H matching and bounded C_U row sum. L[H,H]=0. A[H,U]B1_S equals q A[H,U]1_S with l1 error O(q), since columns A[H,U] sum at most one. A[H,v]L[v,U]1_S=(|S|-e)1_H, since v,y have a common neighbor precisely when eta_y=1; A[v,U]=0. The term A[H,W]L[W,U]1_S is O(q) in l1 (columns sum at most one and external leave budget O(q)). Finally L[H,W]A[W,U]1_S=q 1_H+O(q) in l1: J vertices have unique leave h and unit occupancy except O(q); fan sizes have total deviation O(q); E has total leave degree <=|E|+R=O(q) and bounded d_U. These exhaust the commutator, regardless of heavy degree type. Consequently
    sum_{h in H} |d_S(h)-e/q|=O(1).
Choose one of these integer row values within O(1/q) of e/q by averaging. Since 0<=e<=|S|=q+O(1), it is k_i in {0,1} for sufficiently large q. All but O(1) H rows equal k_i and e=k_i q+O(1). Since every S vertex has eta in {0,1}, all but O(1) vertices in S have eta=k_i. Hence *both* eta and surplus z are constant on each unit class up to O(1) vertices: write eta_i=k_i and z_i=eta_i+sum_j d_ij. All constants in these conclusions are uniform for the fixed histogram, even if the class values vary with q.

The exact surplus and H-neighbor sums from positive_fan_reciprocity.md give
    sum_U z=(s-1-t)q-R-ell+O(1),
    e_G(H,U)=(t-I-1)q+ell+(m-a)+O(1).
It follows that the two nonnegative budgets obey the integer quantizations
    R+ell=(s-1-t-sum_i z_i)q+O(1),
    ell+(m-a)=(sum_i eta_i-(t-I-1))q+O(1).
This is a new necessary condition for all fixed investigated histograms, not just the optimized equality cases.

## 2. Strictly positive slack two forces bounded exceptions

For the stated family define Q(t,s,w) as in optimized_defect.md. Exact expansion gives
    2Q(t,s,w)-(t-2w)(t-2w+2)
      =4+4(u-1)(w-u)(u(w-u+1)-2).
For any integer w, the product on the right is nonnegative: w<=u-1 makes both final factors nonpositive; w>=u makes both nonnegative. Thus every scalar optimized gap is at least 2, with equality of the gap to 2 at w=u. The quadratic envelope dominates every integer p test; this also covers the previous weaker tests. In particular Q(t,s,u)=2r(r+1)+2 and the prior equality classification cannot exclude this family. The immediately smaller allowed s fails at w=u (gap decreases by 4u).

Use the retained nonnegative optimized ledger at p=r (or r+1), as in vacancy_reciprocity.md. The heavy-O case I=0 has extra leading coefficient p(2u+p-1)>2, hence is impossible for large q. For I=1 the gap is 2 and the coefficients of R,ell,m-a are 2u, p^2+(2u-9)p+2u+2, 2pu, all at least 2u for u>=8. Thus
    2u(R+ell+m-a)<=2q+O(1).
Both quantized budgets of section 1 are nonnegative and <q-O(1) for large q, so their integer coefficients must be zero. Therefore R,ell,m-a=O(1), *despite strictly positive optimized scalar slack*. The same argument applies to any fixed histogram for which the optimized deficit is smaller than the relevant positive coefficients and the heavy-O coefficient excludes I=0.

Now |E|=O(1): positive-z W vertices number <=R; every zero-z W vertex not in a fan has its unique leave neighbor in U,W or v, and L_UO, e_O,ell=O(1) by the earlier bounds. Each J_h has q+O(1) members uniformly, by the earlier lower bound |J_h|>=q-Cstar-b_h and sum b_h<=2R. Hence |M_h|=O(1) uniformly. Each U vertex has q-O(1) J neighbors in distinct fans, misses O(1) fans, and d_B(y)=q+O(1) uniformly. The center-specific wedge bound of fan_clique_boundary.md now gives W_y(B)=O(q) uniformly. For any y, the products |N_B(y) intersect S_i||N_B(y) intersect S_j| for i!=j are O(q), since they count either induced wedges centered y or crossing leave edges. One class has Omega(q) leave neighbors of y, the others O(1); the dominant one therefore has q+O(1). Move each vertex to its dominant class; only O(1) move because each departure costs q-O(1) missing old internal leave edges and the global budget is O(q). All the class constants and sizes up to O(1) persist. Each U vertex now has q-O(1) internal leave neighbors. Two vertices of any same class cannot share any J vertex: their q-O(1) common leave neighbors would all lie in a bounded M_h. Hence EVERY J vertex has exactly one U neighbor in each class.

As in the preceding equality proof, count incidence into S_i:
    |J|=sum_{y in S_i} d_J(y)=(q-z_i)|S_i|+O(1)
       =q^2-tq+O(1).
Since |S_i|=q+c_i with bounded integral c_i, we obtain exact |S_i|=q+z_i-t for all sufficiently large q. We also have sum eta_i=t-2, so precisely two vacancy classes (eta=0). All but O(1) H rows have matched H neighbor, d_U=t-2, hence z_h=t.

## 3. Exact two-step quotient and excess-two classification

Choose a clean representative in each class: it has the exact surplus and H-count, exact D row, no neighbor in E, no O leave neighbor, no U neighbor with exceptional surplus or row, and no exceptional H neighbor. Only O(1) U vertices are excluded, since U and H internal low degree is bounded, E total U-degree bounded, L_UO=O(1). Its W neighbors all lie in J. For a clean y in class i and target class j!=i, the unique-codegree upper bound is
    q-z_i + (D^2)_ij + eta_i eta_j <= |S_j|=q+z_j-t.
The three terms count walks through J, U and H, respectively; there is no v-neighbor. The H count uses the previously proved H row concentration, which can be included in the O(1) clean exceptions. Thus
    (D^2)_ij + eta_i eta_j <= z_i+z_j-t                 (1).
This is an actual graph necessity, not merely a positive semidefinite or abstract quotient condition.

Set f_i=z_i-b, K=s-t^2-1+ub=r+1. The exact previous clean row equation is
    sum_j d_ij = b+f_i-eta_i,
    sum_j d_ij f_j=K+u(f_i-eta_i).                    (2)
The total surplus identity gives sum_i f_i=s-1-t-tb=0. The split ledger
    2e_O+Delta+2u(R+ell)=Qq+w_I
and Delta=sum_U f_y(f_y-1)+sum_H(z_h-t)(z_h-t-1)+sum_W z(z-1)
give exact sum_i f_i(f_i-1)=Q=2r(r+1)+2, since all other terms are O(1). Sum the second equation of (2) and use symmetry and the first equation:
    sum_i(f_i^2-eta_i f_i)=tK-u(t-2)=2r^2+2.
Therefore sum_i eta_i f_i=2r and the two vacancy f-values x,y satisfy x+y=-2r. Put k_1=x+r, k_2=y+r. They have sum zero and
    k_1^2+k_2^2+sum_{occupied i} f_i(f_i-1)=2.
All terms nonnegative integers. Thus either both k=0 and exactly one occupied class has f=-1 or 2 while all others have f=0 or1, or k=(1,-1) up to order and all occupied classes have f=0 or1. In either case the vacancy surpluses sum to 2(b-r)=2D=t. By (1) their off-diagonal entry of D^2 is zero. Since D symmetric nonnegative, no quotient row can have positive entries into both vacancy classes.

Write T for the two vacancy classes, V0 for occupied classes with f=0, V1 for those with f=1. There are at most 2u-1 V0 classes: occupied f-values sum to 2r, occupied count t-2=2r+2u-2; an f=-1 anomaly yields 2u-4 zeros, f=2 yields 2u-1, no anomaly yields 2u-2.

Every occupied class has at most THREE T neighbors in its quotient row (counted with multiplicity d_ij). If n is that count, all vacancy f<=-r+1, occupied f<=2, occupied f>=-1, and total row degree <=2r+u+1. The weighted row equation (2) thus gives
    r+1-2u <= sum_j d_ij f_j <=2(2r+u+1)-(r+1)n,
so (r+1)n<=3r+4u+1. Since r=(u-1)^2>4u-3 for u>=8, n<=3. Hence total V0-to-T incidence across the t-unit quotient is at most 3(2u-1).

## 4. Contradiction in both defect patterns

Case A: both vacancies have f=-r and there is one anomalous occupied class. By the zero off-diagonal D^2 entry it has a positive edge to at most one vacancy class. Choose the other vacancy row, with n T-neighbors and l0,l1 V0,V1 neighbors. Equations (2) become
    n+l0+l1=r+u,
    l1=r(n-u+1)+1.
If n>=u then l1>=r+1 but capacity <=r. If n<=u-2 then l1<=1-r<0. Thus n=u-1, l1=1, l0=r.

Case B: the vacancy shifts are +1 and -1, and no anomaly. If the two vacancy classes have a positive mutual quotient entry, their diagonal entries must vanish (D^2 off-diagonal zero), and by symmetry both have the same T-neighbor count n. The high vacancy row gives
    l_hi=r(n-u+1)+1+u+n <= r+u+1-n.
This forces n<=u-1. But the low row gives
    l_lo=r(n-u+1)+1-u-n <= 2-2u<0
for n<=u-1, contradiction. Consequently no mutual entry. For the lower vacancy row all T-neighbors, if any, are in its own class. Equations (2) become
    n+l0+l1=r+u-1,
    l1=r(n-u+1)+1-u+n.
If n>=u, l1>=r+1 exceeds capacity r-1. If n<=u-2, l1<0. Hence n=u-1,l1=0,l0=r.

In both cases at least one vacancy row has r neighbors in V0. Weighted reciprocity is exact ordinary symmetry because all class masses one. Thus r<=3(2u-1), contrary to (u-1)^2>3(2u-1) for every u>=8. This proves the new strict-positive-slack infinite family exclusion.

## Scope and verification

All arguments are for actual simple C4-free graphs, fixed parameters and sufficiently large even q. No explicit threshold for this additional unit-clique extraction argument is optimized; the proof uses only bounded errors and integral locking. It neither solves arbitrary positive slack nor excludes regular witnesses at the actual H2 Ramsey scale. No comprehensive external novelty claim. Eleven auxiliary Lean declarations check the integer budget, polynomial gap, vacancy classification, zero-product implication, row capacities and the two vacancy branches; complete graph-level proof remains mathematical. The pinned checker must be inspected before claiming kernel acceptance.
