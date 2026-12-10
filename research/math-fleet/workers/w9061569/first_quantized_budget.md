# First nonzero quantized surplus budget: augmented fans and a joint second-order bound

Continuation of positive_slack_unit_classes.md, optimized_defect.md, vacancy_reciprocity.md, positive_fan_reciprocity.md and fixed_gap_second_order.md. Preserve W103's rounded-cut attribution. This is a new family at scalar slack exactly 2u: the first threshold where the quantized ordinary-high surplus can genuinely have a nonzero leading coefficient. Neither the previous zero-budget unit-quotient argument alone nor the previous fixed-square-gap theorem covers this case.

**Theorem.** Let a be any fixed even integer at least 100. Put
    u=a^2, r=u^2-2u, t=2u(u-1)=2r+2u, b=t-u=2r+u,
    s=1+t+tb+u.
For all sufficiently large even q, no simple C4-free graph of order N=q^2+q+1-t and minimum degree q has exactly (t+1)(q-t)+s vertices of degree q. Here s is odd and 1<=s<=t^2+1; the prior degree cap gives degrees q or q+1. The optimized scalar gap has minimum 2u>0. The immediately smaller allowed histogram s-2 has negative gap at u, so this gives one additional exclusion at infinitely many shifts beyond the scalar bound. These are fixed shifts with q tending to infinity; no uniform q threshold is claimed, no universal H2 forbidden orders or exact Ramsey root are obtained.

## 1. Reduction to the two quantized budgets

Write Q(w)=t(t+1)+t*w^2+(2(s-1)-2t^2-3t)*w. Set j=w-u. The exact cancellation is
    Q(w)-(t-2w)(t-2w+2)/2
       = 2u+(t-2)j(j+1)-2(u-2)j.
For j<=0 both extra terms are nonnegative; for j>=1 their sum is j[(t-2)(j+1)-2(u-2)]>0. The minimum is 2u at w=u. The optimized envelope dominates every preceding integer-p coefficient choice, and the preceding weaker scalar tests. Subtracting 2 from s subtracts 4u from this gap.

Assume unbounded even q with actual witnesses at the fixed parameters. Use the prior unique-heavy theorem and general unit-class quantizations. Let C,O be the degree q,q+1 classes, z=A1_C-(t+1)1_O, v the unique heavy vertex, H=N(v) subset C, I=1_C(v), U=C minus (H union {v}), W=O minus {v}, m=|H|, a_H=2e_G(H), R=sum_W z, ell=|L(v) intersect O|. All light z are uniformly bounded by M=M(t,s); the heavy z=q-t(1-I). L is the distinct-vertex zero-codegree leave. Every y in U has no v-neighbor, degree q, d_C(y)=z_y and leave degree q-t+z_y. All constants in O(1) and O(q) below may depend on the fixed a (equivalently t,s,u), but not q.

Retain the nonnegative supporting-line defect Dextra in the optimized inequality (vacancy_reciprocity.md). At p=r, the heavy-O leading penalty is r(2u+r-1)>2u, so I=1 eventually. Thus m=q and v is low. The inequality is
    2u R + [r^2+(2u-9)r+2u+2]ell + 2ru(m-a_H) + Dextra
       <= 2u q+O(1).
The coefficients of ell,m-a_H are strictly greater than 2u. The quantizations R+ell=alpha*q+O(1), ell+m-a_H=beta*q+O(1), for nonnegative integer alpha,beta, follow from positive_slack_unit_classes.md section 1, passing to a subsequence if needed. The inequality forces beta=0, hence ell,m-a_H=O(1); alpha is 0 or 1. (All quantities are nonnegative and bounded by fixed multiples of q, so the finitely many integer coefficients can be fixed along a subsequence.) If alpha=1, then R=q+O(1) and Dextra=O(1). If alpha=0, then R=O(1) and the exact unit quotient of sections 2-3 of that note is available.

## 2. General augmented-fan lemma

This step is independent of the special shift arithmetic. In a simple C4-free graph, let h have a fan J_h of odd degree q+1 vertices w whose sole leave neighbor is h. Such w are adjacent h by odd-neighborhood matching. Their blocks B_w=N(w) minus {h} are disjoint of size q, avoid {h} union N(h), and every vertex outside {h} union N(h) has exactly one original neighbor in each B_w.

Let x be another original neighbor of h of the same degree q+1, with at most M+1 leave neighbors. If |J_h|>M+1 then h belongs to L(x). Indeed suppose h,x have common neighbor c (unique by C4-freeness). For w in J_h, B_x=N(x) minus {h} is disjoint from B_w because x,w already share h. The vertex c in B_x is adjacent h, so has no neighbor in B_w: otherwise c,w would share two neighbors. Each of the other q-1 vertices of B_x lies outside {h} union N(h) and has exactly one neighbor in B_w. Thus the cross-block edge count is q-1. Each y in B_w has at most one neighbor in B_x (since any two such neighbors would be common neighbors of y,x), and none is adjacent h. Hence at least one y in B_w has zero common neighbors with x. Disjoint blocks give at least |J_h| leave neighbors of x, contradiction. If x itself belongs to J_h the conclusion holds by definition.

There is also an augmented-block overlap estimate requiring only that x,w both be degree q+1 neighbors of h and that h be in L(x) and L(w), not that either has sole leave h. Their size-q blocks avoid {h} union N(h) and are disjoint. Every y in B_w has exactly one original neighbor w in N(h), since h,y already share w, and y is not adjacent h. For y of degree q, its q-1 other neighbors lie outside {h} union N(h). If none of them belongs to L(x), each has one original neighbor in B_x. These q-1 endpoints are distinct by C4-freeness, and w has no neighbor in B_x. Hence y has exactly one leave neighbor in B_x. This assertion is valid for y in B_w and w distinct from x. Thus if a,b are distinct U vertices in B_x, every common leave neighbor y in U in any other augmented block must be an original neighbor of a vertex of L(x) outside {h} union N(h). No common leave neighbor lies in B_x itself. In our shifted graph, v is in N(h) for h in H, and all other vertices have uniformly bounded original U-degree. It follows that, among the union of any such augmented blocks, the number of common U-leave neighbors of a,b is bounded by (M+1)(t+1+M), irrespective of the number of blocks. Add the number of U vertices missed by that union to bound their entire common U-leave neighborhood.

## 3. Exclude alpha=1: a genuine nonzero quantized budget

Assume R=q+O(1), ell,m-a_H,Dextra=O(1). The W contribution to Dextra is
    sum_W [ z(z-1)+2p*z*(1-eta_H) ],
where eta_H=d_H(x) in {0,1}, because d_U(x)=t+1+z-eta_H and x has no v neighbor. Each term is nonnegative, at least two if z>0 and (z,eta_H)!=(1,1). Hence P={x in W:z_x=1} has |P|=q+O(1), only O(1) W have z>=2, and all but O(1) positive W have an H neighbor. In fact all but O(1) W have an H neighbor, since those without one are exactly the ordinary O leave neighbors of v (ell). The existing internal O-leave concentration gives e_O=O(1).

The positive-fan concentration proof gives a bounded set Y of U vertices containing EVERY endpoint in U of a U-W leave edge. Explicitly, an edge of this type has an endpoint in X={w:d_E(w)>=q/3}, |X|<=D, E=O minus union J_h. A W endpoint has bounded leave degree M+1, so Y can be X intersect U together with the U-leave neighbors of X intersect W. This is stronger than merely bounding the count of those edges, and does not require bounded R.

Call h small if |J_h|<=M+1. There are only O(1) small h: the lower bound |J_h|>=q-Cstar-b_h, sum_h b_h<=2R=O(q), implies that each small h consumes q-O(1) of that budget.

For a nonsmall h, section 2 forces every W neighbor x of h to have h in L(x). A zero-z W neighbor then lies in J_h. For a small h, only O(1) zero-z W neighbors can lie outside J_h: such an x has exactly one leave neighbor y, which is original-adjacent by the odd-neighborhood matching argument. If y were a different vertex of H, x would have two H neighbors; y=v is impossible because N(v)=H. If y lies in W, the bounded e_O gives O(1) such vertices in total. If y lies in U, then y in Y, and for each fixed h,y there is at most one common original neighbor x. Thus the number is bounded uniformly in h. This also proves globally that the zero-z W vertices outside union J_h number O(1), adding those without H neighbor.

For a small h, d(h)=q, d_C(h)<=M, and at most O(1) of its W neighbors have zero z or z>=2. Therefore |P intersect N(h)|>=q-O(1). Since |P|=q+O(1), essentially all P are neighbors of h. Independently the C-row identity (Az)_h=s-t^2-1+t z_h+|L(h) intersect O| has left side at least z_v=q (all surpluses nonnegative). So |L(h) intersect W|>=q-O(1). The zero-z W vertices in this leave set are exactly J_h, by odd-neighborhood matching, and z>=2 contributes O(1). It follows that |P intersect L(h)|>=q-O(1). Intersecting the two subsets of P shows |P intersect N(h) intersect L(h)|>=q-O(1).

For every h in H define the augmented fan F_h={x in W intersect N(h):h in L(x)}. The nonsmall case has all W neighbors, and the small case has the preceding q-O(1) lower bound. Uniformly |F_h|>=q-O(1). Also only O(1) W vertices with H neighbor fail to be in their corresponding F_h, since nonsmall fans have no failures and only O(1) small fans each have O(1) failures. For each h, the augmented blocks B_x for x in F_h are disjoint; each has at least t U vertices, because d_U(x)=t+z_x with its unique H neighbor h. As |U|=tq+O(1), they miss only O(1) U vertices uniformly in h. Consequently the augmented overlap lemma bounds the common U-leave neighborhood of any two U vertices in the same B_x by O(1), uniformly over all augmented fans.

Use now the general t-class partition of U from positive_slack_unit_classes.md section 1, available even with R=O(q). Every S_i has size q+O(1); total missing internal leave edges is O(q). Call a U vertex bad if it misses more than q/8 of the other vertices of its assigned class in the leave. There are O(1) bad vertices. Two nonbad vertices in one class have at least 3q/4-O(1) common U-leave neighbors, so they cannot share an augmented block. Every x in P that belongs to its F_h has t+1 U neighbors and hence at least one bad U neighbor. Two bad U vertices have at most one common original neighbor; thus all but O(1) P vertices have exactly one bad U neighbor, and t nonbad U neighbors, exactly one in each of the t classes.

Choose a bad vertex y with at least delta*q such P neighbors, for a fixed delta>0 (there are only boundedly many bad vertices). For each fixed i, the unique nonbad S_i neighbor y_x of such x is distinct as x varies, since y and y_x share at most one common neighbor. The sum over S_i of missing internal leave counts is O(q); therefore at least one of these y_x misses only O(1) vertices of S_i. The augmented overlap bound for y,y_x then implies |L(y) intersect S_i|=O(1): all except the O(1) missing vertices and y_x itself would be common leave neighbors. Sum over i to get d_{L[U]}(y)=O(1).

The vertex y has q-z_y=q-O(1) original W neighbors. All but O(1) W have an H neighbor, and distinct W neighbors of y must have distinct H neighbors (else y,h share two original neighbors). Hence |L(y) intersect H|=O(1). Including the single v, the total leave degree q-t+z_y now forces |L(y) intersect W|=q+O(1). The C-row identity at y, with no heavy neighbor and bounded light C-degree, gives
    |L(y) intersect W| = sum_{x in N(y) intersect W} z_x + O(1)
                      = |N(y) intersect P|+O(1).
Thus |N(y) intersect P|=q+O(1). Also |L(y) intersect P|=q+O(1), because only O(1) zero-z W outside J_h or z>=2 can contribute a U leave edge.

But for every P vertex in its augmented fan, its H neighbor h is an original-adjacent leave neighbor. The degree q+1 is odd, so the number of unmatched original neighbors is odd; it equals the number of adjacent leave neighbors. Since total leave degree is 1+z=2, there is exactly one such adjacent leave neighbor, namely h. Thus no y in U can be both original-adjacent and leave-adjacent to this x. The intersection N(y) intersect L(y) intersect P consequently has O(1) members. The two sets of sizes q+O(1) inside P of size q+O(1) would have union of size 2q+O(1), contradiction. This excludes the nonzero alpha=1 budget, using actual fan geometry, not the old zero-budget quotient. The argument in this section in fact excludes any fixed histogram sequence satisfying I=1, ell=O(1), e_O=O(1), R=q+O(1), and only O(1) W vertices with z>=2, using the general approximate unit partition and concentration assumptions; it need not assume equality of the U supporting lines.

## 4. Exclude alpha=0: a new shared-defect second-order estimate

Now R,ell,m-a_H=O(1). Use exact unit classes, symmetric nonnegative integral D, eta_i in {0,1}, precisely two vacancies eta=0, and z_i=b+f_i, as established in positive_slack_unit_classes.md sections 2-3. Their row and off-diagonal capacity equations are
    sum_j D_ij=b+f_i-eta_i,
    sum_j D_ij f_j=K+u(f_i-eta_i),  K=r+u,
    (D^2)_ij+eta_i eta_j<=z_i+z_j-t (i!=j).
The exact moment ledgers yield sum_i f_i=u and sum_i f_i(f_i-1)=Q(u)=2r(r+1)+2u. Summing the weighted row using symmetry gives sum_occ f_i=(b-u+1)u+Q(u)-tK+u(t-2)=2r+u. Thus the vacancy deviations are -r+k and -r-k, and
    2k^2+sum_occ f_i(f_i-1)=2u.
In particular |k|<=a, and each occupied |f_i|<=2a=M0. The two vacancy surpluses sum to t, so the capacity forces their off-diagonal D^2 entry zero. Every row can meet at most one vacancy, since D is symmetric and nonnegative.

For an occupied row with total vacancy multiplicity n_j, its degree is <=2r+u+M0 and weighted sum >=r-u*M0. Every occupied weight <=M0 and every vacancy weight <=-r+M0, so
    r*n_j <= (2M0-1)r+2M0*u+M0^2.
Since a>=100, 2M0*u+M0^2=4a^3+4a^2<r=a^4-2a^2. In particular n_j<=2M0=4a. Let V0,V1 be occupied f=0,1 and A the remaining occupied classes. The defect gives |A|<=u, sum_A |f|<=2u (for integer f outside {0,1}, |f|<=f(f-1)). The occupied sum gives |V0|=u-2+sum_A(f-1)<=3u. By symmetry every vacancy row has <=16a*u incidences to V0 union A and anomalous weighted contribution A_f of absolute value <=8a*u.

Fix either vacancy i of weight -r+k_i, |k_i|<=a. Let n be its total vacancy multiplicity, concentrated in one class of weight -r+k' (choose either if n=0). Let l1 be its V1 multiplicity. The weighted row equation reads
    l1+A_f=r(n-u+1)+u(1+k_i)-k'n.
If n<=u-1, then l1<=u(1+2a)+8a*u=u(1+10a). Its degree is therefore <=u-1+16a*u+(1+10a)u=(26a+2)u-1, whereas its exact degree r+u+k_i>=a^4-a^2-a exceeds that for a>=100. Hence n>=u for both vacancy rows.

Choose the smaller vacancy weight, i.e. k=k_i<=0. Its diagonal second moment is at least n^2+r+u+k-n>=u^2+r+k. Applying D to the weighted row and using the zero other-vacancy second moment, the occupied weighted second-order sum T satisfies (the exact calculation is as in fixed_gap_second_order.md)
    T >= L=K(r+2u+k)-u(r+k)+r^2-k^2.
The off-diagonal capacity gives (D^2)_ij<=r+k+f_j for occupied j. Write S=sum_occ f_j=2r+u, Nminus=sum_occ max(-f_j,0), Hplus=sum_{occ,f_j>=0} f_j(f_j-1). Discarding negative weighted entries,
    T <= (r+k+1)(S+Nminus)+Hplus.
Crucially the same defect must pay for both quantities: 2*Nminus+Hplus<=sum_occ f_j(f_j-1)<=2u. Thus Nminus<=u, r+k-1>=0, and
    T <= (r+k+1)S+(r+k-1)Nminus+2u
      <= (r+k+1)(S+u)=(r+k+1)(2r+2u).
This joint-defect bound improves the preceding separate positive and negative mass bounds, which would count the same defect twice. Direct expansion with r=u^2-2u and K=r+u gives
    L-(r+k+1)(2r+2u)=2u-k(k+u^2)>=2u>0,
because -a<=k<=0 and a<=u^2. Contradiction.

Both possible quantized budgets are excluded, proving the theorem. The main new obstacle resolved here is the first nonzero quantized R budget. The geometry yields an augmented-fan theorem with bounded overlap even when some ordinary high vertices have two or more leave neighbors. For higher budgets alpha>=2, the final adjacency/leave disjointness capacity no longer gives a contradiction by itself; the concentrated exceptional vertices and their incidence patterns remain a natural next problem.

## Verification and scope

Thirteen auxiliary Lean declarations in regular/FirstQuantizedBudget.lean formalize the gap, restored high defect, finite injection/overlap bounds, moment cancellation, joint defect and signed upper estimate, row caps and strict second-order discrepancy. The graph-level augmented-fan proof and asymptotic extraction are mathematical, not fully Lean formalized. Inspect the exact strict checker before recording success. No comprehensive external novelty claim.
