# Rich sole-leave fans cannot support matched hubs (G22)

Continuation of positive_slack_unit_classes.md, paired_surplus_budget.md, and optimized_defect.md. Preserve W103 rounded-cut attribution. New theorem for actual irregular witnesses; no exact Ramsey root.

**Theorem.** Fix even t>=4 and odd 1<=s<=t^2+1. If actual simple C4-free minimum-degree-q graphs with N=q^2+q+1-t and c=(t+1)(q-t)+s degree-q vertices exist for arbitrarily large even q, then 3s>=3t^2-4t+16. Their heavy neighborhood contains O(1) original edges. For s<t^2+1 the heavy vertex is low and its ordinary-high leave degree is q+O(1). The bounded-heavy-leave branch can occur only at s=t^2+1 with R=O(1). Constants depend on fixed t,s. Prior degree cap forces the two-degree condition.

## 1. Universal finite obstruction

For a simple C4-free graph with A original adjacency, L zero-codegree leave, g degrees, A²=diag(g-1)+J-L, so (AL-LA)_xy=(g_x-g_y)(1-A_xy).
For degree-q h let J_h be the set of adjacent degree-(q+1) x with L(x)={h}. If J_h nonempty, for any degree-(q+1) w and x in J_h,
    A_wh=(AL)_wx=(LA)_wx>=L_wh.
Thus L(w,h) implies A(w,h). If |J_h|>d_L(w) the reverse also holds: with A_wh=1 but L_wh=0, every x in J_h needs a distinct member of L(w) in N(x) minus {h}, since the blocks are disjoint.

Let h,k be adjacent degree-q vertices with a common original neighbor and both J_h,J_k nonempty. For x in J_h, x,k share h, so no other common neighbor; A_xk=0 because otherwise x,h have common k. Then (AL)_xk=(LA)_xk+1=A_hk+1=2. No degree-(q+1) vertex w contributes, since L_wk implies A_wk by J_k nonempty and w would be a second common neighbor of x,k. Also h does not contribute because h,k share a neighbor. Hence each x in J_h has two distinct leave neighbors of k of degree other than q+1 in N(x) minus {h}. Distinct blocks are disjoint; add J_k, whose members have degree q+1. Therefore
    2|J_h|+|J_k|<=d_L(k), 2|J_k|+|J_h|<=d_L(h).
This is a finite unconditional graph theorem, not an asymptotic-only count.

## 2. Almost independent heavy neighborhood and quantized alternatives

Use previous notation v,H=N(v) subset C,I=1_C(v),m=|H|=q+1-I,a=2e_G(H),U=C minus (H union {v}),W=O minus {v},z=A1_C-(t+1)1_O,R=sum_W z,ell=|L(v) intersect O|. The established light surplus bound is uniform and R,ell=O(q). H induces a matching. The approximate fan estimates in positive_slack_unit_classes.md give sum_h ||J_h|-q|=O(q), so all but O(1) hubs have |J_h|>=q/2. If an H edge has both endpoints rich, they share v; section 1 gives 3q/2<=d_L(k)=q-t+z_k=q+O(1), impossible. Since H is a matching, a=O(1) and m-a=q+O(1) for every fixed investigated histogram, with no bounded-budget assumptions.

The earlier t-unit approximate classes have eta_i in {0,1} H-incidence constants, z_i low-surplus constants, and
    R+ell=(s-1-t-sum_i z_i)q+O(1),
    ell+(m-a)=(sum_i eta_i-(t-I-1))q+O(1).
Pass to a subsequence with constants and I fixed. Hence ell=beta q+O(1), beta=sum eta-t+I, an integer with 0<=beta<=I. Either ell=O(1), or I=1,ell=q+O(1),all eta_i=1.

## 3. Bounded ell: corrected exact quotient has one vacancy

If ell=O(1), paired_surplus_budget.md sections 1-3 (which need neither I=1 nor bounded unmatched count) give R=alpha q+O(1), alpha even, a bounded active U-set K, and all but O(1) W either zero-surplus fan vertices or clean z=1 with one active original and reciprocal active leave neighbor. Every U vertex has O(1) H-leave neighbors; aggregate W-leave incidence on U minus K is O(1). Uniform fans have |J_h|=q+O(1); this follows from direct incidence capacity and the bounded internal O-leave estimate, independent of heavy type/matching size.

The refinement argument of section 4 of that note uses bounded ell only until its later vacancy count: nonactive U vertices have q+O(1) U-leave degree and q-O(1) J neighbors in distinct fans (at most one neighbor per clean active source group, by codegrees with the active source). The center-specific wedge charge is O(q) per vertex; dominance in one approximate class follows by the crossing-product bound. Move O(1) exceptions and remove K to obtain t classes T_i with uniform q-O(1) internal leave neighborhoods. Augmented block overlap forbids two members of one class in a single fan block. Each clean W hits each T_i once (zero surplus has t U neighbors, no active except O(1); positive has t+1 with one active). Counting original incidence gives (q-z_i)|T_i|+O(1)=|W|+O(1)=q^2-tq+O(1), hence |T_i|=q+z_i-t exactly. Nonnegative integral symmetric D is the U quotient, D1=z-eta. Each U vertex has at most one H neighbor, so the H-incidence constants survive the bounded changes. Now sum eta=t-I. All but O(1) h in H are unmatched, have no K neighbor, exactly one U neighbor in each occupied class, z_h=t, and q-t-1+I W neighbors. Rich fan duality in section 1 gives N(h) intersect W=L(h) intersect W exactly.

Choose such a typical h avoiding exceptional W occupancy, exceptional U quotient rows, and the H-leave neighbors of K. Only O(1) h are excluded: W/U have at most one H neighbor and K has bounded H-leave degrees. No H leave neighbor of h (they share v); v is a leave neighbor of h since h has no H original neighbor. Its leave degree is q. Consequently sum_i |L(h) intersect T_i|=q-(q-t-1+I)-1=t-I.

Count codegrees from h into T_i: through W q-t-1+I (every such W hits T_i once), through its U neighbors (D eta)_i, through v none, through H none. Thus
    |L(h) intersect T_i|=z_i+1-I-(D eta)_i
                        =eta_i+1-I+(D(1-eta))_i.
Sum and compare: 0=t(1-I)+sum_i (D(1-eta))_i. Nonnegativity forces I=1 and the single vacancy's D column zero. By symmetry its row is zero, so its surplus z_j=0. Pick a clean low y in this class avoiding bounded W-leave endpoints. Since v low, L(y) intersect O empty. The exact low C-row identity (Az)_y=s-t^2-1+t z_y+|L(y) intersect O|, and z>=0, now give s>=t^2+1. In range this forces equality. Every original neighbor of y then has z=0. If alpha>0 almost every representative in each T_i has a clean z=1 neighbor in each active source group: the active has O(1) U-leave and O(1) original neighbors outside the group, each with bounded U-degree (same codegree argument as paired_surplus_budget.md section 4). Choose y avoiding these exceptions, contradiction. Hence alpha=0. This eliminates the entire bounded-ell branch below the endpoint without relying on any old two-vacancy contradiction.

## 4. Growing ell and linear bound

If beta=1, I=1 and ell=q+O(1). Every W vertex counted by ell lacks an H neighbor, so has v as a nonadjacent leave neighbor. Its odd original degree forces an adjacent leave neighbor (neighborhood matching), hence z>=1 from d_L=1+z. Thus R>=ell.

The exact optimized ledger (optimized_defect.md (6)) is
    [2p(t-(1+I)u)-Q-p(p-1)(1+I)]q + 2uR
    + [2u(p+1)+p(p-1)-2p(I+3)+2]ell + 2pu(m-a) <= O(1)
for positive integer p and 2<=u<=t, Q=t(t+1)+tu^2+(2(s-1)-2t^2-3t)u. Coefficients of retained budgets nonnegative. Insert I=1,ell=q+O(1),R>=ell,m-a=q+O(1) and divide by q. This yields Q>=2pt-p(p-1)-8p+4u+2. Choose u=3,p=t-3. RHS=t^2-7t+26, Q=6s-5t^2+t-6, so 3s>=3t^2-4t+16. Bounded-ell endpoint s=t^2+1 also satisfies this. This proves eventual exclusion for every fixed odd s below that line and the claimed structural alternatives. Previously optimized correction was -t^(3/2)/sqrt(2)+O(t); now it is -4t/3+16/3. No simultaneous growing-t claim.

## Scope

Full graph-level proof is mathematical and uses prior unit extraction and paired-budget lemmas. Separate Lean module checks the finite commutation, counting and polynomial components; do not claim kernel acceptance before actual checker. This does not exclude the remaining ell=q+O(1) range, larger histograms or regular witnesses at actual H2 scale. No comprehensive external novelty claim. W103 intake preserved.
