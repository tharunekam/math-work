# Arbitrary fixed positive optimized gap: weighted second-order quotient contradiction

Continuation of positive_slack_unit_classes.md and double_gap_two.md. W103's rounded-cut attribution preserved. This is a new uniform-in-the-perturbation theorem, not another replay of the gap-two histogram. The proof uses the actual unit-class structure and an exact weighted second-order inequality, not just row-capacity tests.

**Theorem.** For any positive integer d and integer u>=100(d+1)^4 with (d-1)(u-1) even, set
    r=u^2-2u+d, t=2u(u-1)+2d=2r+2u, b=t-u=2r+u,
    F=-(d-1)(u-1), s=1+t+tb+F.
For all sufficiently large even q, no simple C4-free graph on q^2+q+1-t vertices with minimum degree q has exactly (t+1)(q-t)+s degree-q vertices. All preceding optimized scalar tests pass strictly, with minimum gap 2d^2. The prior +2 shift theorem covers d=1; every fixed d>=2 supplies a new infinite family, with arbitrarily large fixed positive gaps. The u threshold is deliberately crude. The graph-order threshold on q may depend on both d and u; no simultaneous growing-parameter claim in q is made. No universal forbidden orders at the H2 Ramsey scale follow.

## 1. Parameters and passage of scalar tests

The parity assumption makes s odd, and 1<=s<=t^2+1 since s=1+t^2-(u-1)t+F with t large and F nonpositive. The existing degree cap forces degrees q or q+1. Define
    Q(w)=t(t+1)+t*w^2+(2(s-1)-2t^2-3t)*w.
Exact expansion, writing j=w-u, gives
    Q(w)-(t-2w)(t-2w+2)/2
      = 2d^2+(t-2)j(j+1)-2(d+1)(u-1)j.
For integer j<=0, both extra contributions are nonnegative. For j>=1, factor j[(t-2)(j+1)-2(d+1)(u-1)]; it is positive since t-2>(d+1)(u-1). Thus the minimum is 2d^2 at j=0. The optimized integer-p envelope dominates all preceding scalar tests, as in vacancy_reciprocity.md. The immediately smaller allowed histogram s-2 has gap 2d^2-4u<0 at w=u, so this new exclusion advances the contiguous edge bound. For each d the shifts are unbounded; for fixed distinct d the families are disjoint after finitely many initial parameters (since adjacent values of u(u-1) separate without bound).

## 2. Exact unit quotient from bounded quantized budgets

Assume arbitrarily large even q actual witnesses at fixed d,u. Use the general quantizations from positive_slack_unit_classes.md. Notation: v unique heavy vertex, H=N(v) subset C (degree-q set), I=1_C(v), U=C minus (H union {v}), W=O minus {v}, R=sum_W z, ell=|N_L(v) intersect O|, m=|H|, a=2e_G(H). In the optimized ledger choose w=u, p=r. The heavy-O leading coefficient exceeds that of heavy-C by p(2u+p-1)>2d^2. Hence I=1 eventually. The remaining gap is 2d^2, and the three retained coefficients of R,ell,m-a are 2u, p^2+(2u-9)p+2u+2, 2pu, at least 2u. Thus
    2u(R+ell+m-a)<=2d^2 q+O_{d,u}(1).
Since u>d^2, both nonnegative quantized budgets R+ell and ell+m-a have coefficient zero in their integer-multiple-of-q representations. Therefore R,ell,m-a=O_{d,u}(1).

The exact unit-class extraction and clean-row conclusions of positive_slack_unit_classes.md sections 2 and 3 depend only on those bounded budgets and the fixed parameter hypotheses. Hence there are t unit classes S_i of exact size q+z_i-t, precisely two vacancies eta_i=0 and t-2 occupied classes eta_i=1. Their original quotient D is nonnegative integral symmetric, with f_i=z_i-b and
    sum_j D_ij=b+f_i-eta_i,                       (1)
    sum_j D_ij f_j=K+u(f_i-eta_i),                (2)
    (D^2)_ij+eta_i eta_j<=z_i+z_j-t (i!=j),       (3)
where K=s-t^2-1+ub=r-(d-1)u+2d-1. Equations (1)-(3) apply to the actual graph via clean representatives and exact fan occupancy. The exact surplus and split-ledger limits give
    sum_i f_i=F,
    sum_i f_i(f_i-1)=Q(u)=2r(r+1)+2d^2.
Sum (2), using symmetry and (1). The occupied sum is
    S_occ=(b-u+1)F+Q(u)-tK+u(t-2)=2r+F.
The two vacancy deviations x,y have x+y=-2r; write x=-r+k_1, y=-r+k_2, with k_1+k_2=0. The defect identity is
    k_1^2+k_2^2+sum_occ f_i(f_i-1)=2d^2.         (4)
All terms nonnegative. In particular |k_i|<=d. The two vacancy surpluses sum to t, so (3) forces the off-diagonal vacancy entry of D^2 to vanish. No row of D can meet both vacancies.

## 3. Each vacancy has at least u vacancy incidences

Let M=2d+1. Equation (4) gives |f_i|<=M on occupied classes and at most d^2 anomalous occupied classes (f not in {0,1}). Write V0,V1 for the f=0,1 occupied classes and A for anomalies. Since the sum of anomaly deviations has absolute value <=Md^2 and the occupied total is 2r+F,
    |V0|<= (d+1)(u-1)+Md^2.
For any occupied row let n_j be its multiplicity of vacancy neighbors. From (1),(2), its degree is at most 2r+u+M and its weighted sum is at least r-(M+d)u. Every vacancy f<=-r+d and all occupied f<=M. Therefore
    (r-d+M)n_j <= (2M-1)r+(2M+d)u+M^2.
Our u threshold guarantees (2M+d)u+M^2<r, hence n_j<=2M. By symmetry a vacancy row has at most 2M|V0| zero incidences, at most 2Md^2 anomalous incidences, and anomalous weighted sum of absolute value <=2M^2d^2.

Fix a vacancy i with f_i=-r+k. Write n for its multiplicity of vacancy incidences. By (3) it meets at most one vacancy class, whose deviation is -r+k' with |k'|<=d (choose either if n=0). Let l_1 be its multiplicity of V1 incidences, and A_f its anomalous weighted sum. Equation (2) gives
    l_1+A_f=r(n-u+1)+(K-r)+uk-k'n.
If n<=u-1 then l_1<=2du+2d+2M^2d^2. Its entire row degree is then at most
    u-1+2M[(d+1)(u-1)+Md^2]+2Md^2+2du+2d+2M^2d^2.
But (1) gives degree r+u+k>=r+u-d, strictly greater than that upper bound. To see the finite comparison, put h=d+1>=2; M<=2h and the displayed upper bound is at most 7h^2*u+22h^4. Since u>=100h^4 and r>=u^2/2, it is strictly less than r. The earlier cap inequality follows as well from (2M+d)u+M^2<=5hu+4h^2<r. Hence n>=u for both vacancy rows.

## 4. New weighted second-order contradiction

This is the decisive additional step; it handles arbitrary bounded defect (4), without classifying anomaly patterns. Let i be either vacancy and write f_i=-r+k, n>=u. By symmetry and integrality,
    (D^2)_ii=sum_j D_ij^2 >= n^2+(r+u+k-n)>=u^2+r+k.
Here the vacancy multiplicity n is concentrated in one entry, and the remaining nonnegative integers have squares at least themselves.

Apply D to (2), i.e. D f=K*1+u(f-eta). For this vacancy row, (D eta)_i=r+u+k-n, so exactly
    (D^2 f)_i=K(r+u+k)+u[K+u(-r+k)-(r+u+k-n)].
The other vacancy contributes zero by (3). Consequently the occupied weighted second-order sum T_i=sum_occ f_j (D^2)_ij satisfies
    T_i=(D^2 f)_i+(r-k)(D^2)_ii
        >= K(r+2u+k)-u(r+k)+r^2-k^2 = L.
On the other hand, (3) gives (D^2)_ij<=r+k+f_j for every occupied j. All entries are nonnegative, so negative weights may be discarded. Put P1=sum_occ max(f_j,0), P2=sum_occ max(f_j,0)^2. Then
    T_i <= (r+k)P1+P2.
For every integer f, 2 max(-f,0)<=f(f-1) and max(f,0)^2<=max(f,0)+f(f-1). By (4) and the occupied sum,
    P1<=2r+F+d^2, P2<=P1+2d^2.
Since r+k+1>0, we conclude
    T_i <= (r+k+1)(2r+F+d^2)+2d^2 = U_bound.
However direct expansion gives
    L-U_bound = r(u-d^2+d-k-2)-d^2*k-3d^2+d*k-2d*u^2
                +5d*u-d-k^2-k*u+2u^2-3u+1
              >= r(u-d^2-2)-2d*u^2-(d+3)u-(d^3+5d^2+d)
              >= r(u-d^2-5d-6)>0.
The first inequality uses |k|<=d; the second uses u^2<=2r, u<=r, d^3+5d^2+d<=r, and the strict final inequality follows from u>=100(d+1)^4. This contradicts the simultaneous lower/upper bounds on T_i.

The contradiction proves the theorem. The mechanism is that the vacancy self-return contribution forced by integral row multiplicity raises its signed second-order sum by order u*r beyond the total off-diagonal capacity, even with arbitrary fixed perturbation defect.

## 5. Verification and scope

Ten Lean auxiliary declarations in regular/FixedGapSecondOrder.lean cover the polynomial gap and nonnegativity, moment cancellation, negative/positive integer defect inequalities, diagonal and weighted second-order lower bounds, signed finite-sum upper bound, exact comparison expansion and finite strict discrepancy. The full graph-level theorem is mathematical and depends on the preceding unit-class extraction, not fully kernel-formalized. Inspect the actual strict checker receipt before asserting success.

Exact local audit: 416 large admissible parameter certificates through d=10000, 3744 gap replays, 40002 signed defect tests, 40880 comparison checks, 122640 diagonal checks, 367920 lower-bound checks. Genuine C4-free atlas controls: 193 graphs (179 irregular), 7326 signed weighted path inequalities, 9495 negative nonzero terms, 48 tight inequalities. This audit checks exact arithmetic and signed path bounds, not actual asymptotic witness construction. Repeat execution byte-identical. Source SHA256 d9485c64ad7d7f34e7baa3ffc1e8623b4b5f1119b03a30a4c45f340063288d7b; JSON SHA256 364a985787eb5317ba92409e1ee6ea74c81ff4e8023f2a2f8f469a50b06a582b.

No comprehensive external novelty claim, no regular H2 obstruction, no general root proof. Future direction: extend this weighted second-order inequality to nonzero quantized budgets, or general histograms not of this fixed-perturbation form.
