# Vacancy reciprocity at the optimized boundary (G22)

Continuation of optimized_defect.md and positive_fan_reciprocity.md. Actual graph theorem, not the Ramsey root. W103 attribution preserved.

**Theorem.** For each fixed odd integer u>=5 put
    t=2u(u-1), p=(u-1)^2, b=t-u, s=t^2-2u^3+4u^2-u.
Then for all sufficiently large even q, no simple C4-free graph of order q^2+q+1-t and minimum degree q has exactly (t+1)(q-t)+s degree-q vertices. Here t>=40, so the existing degree cap forces degrees q,q+1. These are previously unresolved equality histograms: every old optimized scalar test passes. The proof below uses only fixed-parameter O_u(1) errors, not a limit exchange or graph enumeration.

**Old tests.** s is odd and 1<=s<=t^2+1. At w=u the polynomial Q from optimized_defect.md is exactly 2p(t-2u-p+1), since 2p=t-2u+2. For an arbitrary integer w,
    Q(t,s,w)-(t-2w)(t-2w+2)/2
      = (w-u)((t-2)w-t^2/(2u)).
The second root t^2/[2u(t-2)] = (u-1)+(u-1)/(u(u-1)-1) lies strictly between u-1 and u. Thus the difference is nonnegative at every integral w. For any integral P, the gap from (t-2w)(t-2w+2)/2 to 2P(t-2w-P+1) is 2(P-(t-2w)/2)(P-(t-2w)/2-1)>=0. All old positive-fan and half-defect tests are special cases or weaker, and Q>=0 (the quadratic upper envelope is nonnegative at even t). In particular no previously excluded histogram is counted.

**Restore the defect.** Use the notation and exact identities in optimized_defect.md, with heavy vertex v, H=N(v) subset C, I=1_C(v), U=C minus (H union {v}), W=O minus {v}, z light bounded by M=M(t,s), R=sum_W z, ell=|L(v) intersect O|, m=|H|, a=2e_G(H). Denote
    Dextra = 2p Tdef - (2p-1)Delta + p(p-1)V.
It is nonnegative and dominates the sum of the individual supporting-line gaps on H and U, since the W contribution to Tdef is at least Delta_W and Delta_W>=0. In the optimized inequality one may retain Dextra on the left exactly. At the chosen equality coefficient, the leading coefficient for I=0 exceeds that for I=1 by p(2u+p-1)>0, hence I=0 is impossible for sufficiently large q. For I=1 the leading coefficient is zero, and the coefficients of R, ell, m-a are strictly positive: the ell coefficient is (p-2)(p-3)+2(u-2)(p+1)>0. The right side is a constant depending only on u. It follows that
    R, ell, m-a, Dextra = O_u(1).
If that constant is negative the contradiction is already immediate. By the earlier concentration estimate L_UO<=R+ell+E0, the number of U-to-O leave edges is O_u(1).

For a H vertex write d=z-t and a_h=d_H(h) in {0,1}. Its gap is d(d-1) if a_h=1 and (d+p-1)(d+p) if a_h=0. All but O_u(1) H vertices have a_h=1 and d in {0,1}. The exact identity sum_H d=ell-K0=O_u(1), plus bounded light z, now gives d=0 for all but O_u(1) H vertices.

For y in U let eta=d_H(y) in {0,1}, f=z-b. Its gap is f(f-1) if eta=1 and (f+p-1)(f+p) if eta=0. All but O_u(1) vertices have the respective values f in {0,1} or {-p,-p+1}. Put T0,T1 for eta=0 and f=-p,-p+1; V0,V1 for eta=1 and f=0,1 (these names are vertex sets, not the scalar V0 of optimized_defect.md). The omitted vertices have bounded C-degree, as do all H,U vertices. There are only O_u(1) U vertices adjacent to a bad H or U vertex, since those vertices have bounded C-degree. Positive W vertices have number at most R and C-degree at most t+1+M, so only O_u(1) U vertices see any positive W surplus. Only O_u(1) U vertices have any O leave neighbor. Call a U row clean if its own value and the values of all U neighbors are good, every H neighbor has d=0, all W neighbors have z=0 and it has no O leave neighbor. Thus all but O_u(1) U rows are clean. Since G[U] has bounded degree, edges incident with unclean rows contribute O_u(1) to every count below.

**Type counts.** With I=1, |U|=tq+O_u(1), Htot=(t-2)q+O_u(1), and sum_U f=(s-1-t-tb)q+O_u(1)=(u-1)q+O_u(1). Thus
    |T0|+|T1|=2q+O_u(1), |V0|+|V1|=(t-2)q+O_u(1),
    |T1|+|V1|=(u-1+2p)q+O_u(1),
    |V0|=(u-3)q+|T1|+O_u(1)<=(u-1)q+O_u(1).
The same counts hold up to O_u(1) for clean rows.

**New local integral restriction.** Set K=s-t^2-1+ub=u^2-u-1=b-p=p+u-2. For a clean row the exact weighted reciprocity row equation (positive_fan_reciprocity.md) reduces to
    d_U(y)=b+f_y-eta_y,
    sum_{w in N(y) intersect U} f_w=K+u f_y-u eta_y.
Write n0,n1,l0,l1 for its counts of neighbors in T0,T1,V0,V1, and n=n0+n1. For a clean T_e row (e=0,1) the two equations give
    n+l0+l1=K+e,
    -p*n+n1+l1=K-up+u e,
    p(u-n)=(u-1)e+n0+l0.
Hence n<=u. Equality n=u forces e=0, n0=l0=0, so all u T-neighbors lie in T1. Call such a clean row exceptional type A (not a bad row). Every other clean T row has n<=u-1 and therefore
    l1 <= K-p+u e = u-2+u e,
    l0 >= K+e-(u-1)-(u-2+u e) >= p-2u+2=(u-1)(u-3).
For a clean V0 row the same equations imply p*n=p+u-1-n0-l0; since p>u-1 this gives n<=1.

**Reciprocity contradiction.** Let A be the number of clean T rows of exceptional type A and B the number of other clean T rows. Every A has u T1 neighbors, and each clean T1 belongs to B and has at most u-1 T-neighbors. Unclean T1 contribute O_u(1) because G[U] has bounded degree. Thus u A<=(u-1)B+O_u(1), which implies A<=B+O_u(1). With A+B=2q+O_u(1), B>=q-O_u(1). Counting edges to V0 from B now yields
    (u-1)(u-3)(q-O_u(1)) <= e_G(T,V0) <= (u-1)q+O_u(1).
The upper bound follows from the clean V0 row restriction and bounded degree of unclean V0. Since u>=5, (u-1)(u-3)>u-1. Contradiction for all sufficiently large q.

The conclusion excludes one new boundary histogram at each of infinitely many shifts t=2u(u-1) (odd u>=5). It also improves the contiguous conditional edge bound by one at these shifts since the optimized bound at w=u excludes all smaller allowed s. No claim of an explicit uniform q threshold, general growing u, external novelty, or universal H2 forbidden orders. Full graph-level proof mathematical; auxiliary Lean statements check the exact local arithmetic and reciprocity budget.

## The small equality shift u=3

The same equality reduction and clean-row construction apply at u=3: t=12, p=4, b=9, s=123, K=5. The ell coefficient is positive; all old scalar tests pass by the same root factorization. The previous coarse reciprocity discrepancy is not positive here. Instead there are exactly twelve integral clean row profiles. In order T0,T1,V0,V1, each profile gives the following vector of neighbor counts:
    T0: (2,0,2,1), (1,1,3,0), (0,3,0,2)
    T1: (1,0,5,0), (2,0,0,4), (1,1,1,3), (0,2,2,2)
    V0: (0,0,6,2), (1,0,1,6), (0,1,2,5)
    V1: (0,0,4,5), (0,1,0,8).
These are exactly the nonnegative integer solutions of degree equations d=5,6,8,9 respectively and weighted row equations -4n0-3n1+l1=-7,-4,2,5 respectively.

Use the exact dual coefficients
    (33,99,-123,-93,20,123,69,-24,-6).
The first three multiply the total T count, total V count, and total type-1 count. The remaining six multiply signed row-incidence imbalances for unordered type pairs 01,02,03,12,13,23, where the first type's outgoing count is positive. For each of the twelve profiles the resulting value is nonnegative, in displayed order:
    196,0,0; 348,0,0,0; 87,43,0; 0,0.
For clarity the per-row weights are
    T0: 33-93n1+20l0+123l1
    T1: -90+93n0+69l0-24l1
    V0: 99-20n0-69n1-6l1
    V1: -24-123n0+24n1+6l0.
Summing over clean rows, all six imbalances are O(1) because G[U] has bounded degree and only O(1) rows are unclean. The first three counts are 2q+O(1), 10q+O(1), 10q+O(1) by the type-count equations above. The total dual weight is therefore -174q+O(1), contradicting its nonnegativity. More explicitly, if every count and imbalance has absolute error at most E, then 174q<=590E, so the contradiction is finite once q>590E/174.

Thus the theorem also holds for odd u=3. The twelve-row certificate is exact integer arithmetic; no numerical LP result is needed. Together with the infinite family this excludes the previously unresolved optimized equality at every odd u>=3.
