# Adjacent-double-optimizer positive gap two: a second infinite excluded histogram family

Continuation of positive_slack_unit_classes.md, optimized_defect.md and vacancy_reciprocity.md. This is a different family from t=2u(u-1)+2, not a replay. W103's rounded cut attribution is preserved. All O(1) terms below are uniform in q for fixed u.

**Theorem.** For every integer u>=8, let
    t=2u(u-1)-2, r=t/2-u=u^2-2u-1, b=t-u=2r+u,
    s=1+t+t*b+2(u-1).
For all sufficiently large even q there is no simple C4-free graph of order q^2+q+1-t with minimum degree q and exactly (t+1)(q-t)+s vertices of degree q. The established degree cap forces degrees q,q+1. This excludes one additional contiguous histogram at each such shift. It does not establish universal forbidden orders for the H2 Ramsey root.

## 1. Strict passage of all preceding scalar tests

Here t is even, s is odd and 1<=s<=t^2+1. Write
    Q(w)=t(t+1)+t*w^2+(2(s-1)-2t^2-3t)w.
Expansion gives the exact identity
    Q(w)-(t-2w)(t-2w+2)/2 = 2+(t-2)(w-u)(w-u+1).
The product is nonnegative for every integer w, and equality of the gap to 2 occurs at both w=u-1 and w=u. The optimized envelope dominates every integral p test (as in vacancy_reciprocity.md). Thus all previous scalar tests pass strictly, whereas the immediately smaller allowed s fails at w=u (gap decreases by 4u). This shift family is disjoint from the previously excluded positive-gap-two shifts t=2u(u-1)+2 and from the equality families.

## 2. Transfer of the general unit-class theorem

Assume an unbounded sequence of actual witnesses at the stated fixed parameters. Use the notation of positive_slack_unit_classes.md: v the unique heavy vertex, H its neighborhood within the low-degree set C, I=1_C(v), U=C minus (H union {v}), W=O minus {v}, m=|H|, a=2e_G(H), R=sum_W z, ell=|N_L(v) intersect O|, z the surplus. The general unit-class quantizations there give R+ell and ell+m-a as nonnegative integer multiples of q up to O(1). In the optimized ledger choose w=u and p=r. The heavy-O leading coefficient exceeds the heavy-C coefficient by p(2u+p-1)>2, so I=1 for large q. The remaining leading gap is 2. The coefficients of R,ell,m-a are 2u, p^2+(2u-9)p+2u+2, 2pu, all at least 2u for u>=8. Thus 2u(R+ell+m-a)<=2q+O(1), forcing both quantized integers to be zero for large q. In particular R,ell,m-a=O(1).

Apply the exact unit-class argument of positive_slack_unit_classes.md, section 2; the occupancy, error estimates and exact size argument there used bounded R,ell,m-a, not the specific earlier polynomial parameters. There are t unit classes S_i of size q+z_i-t, with two vacancy classes (eta_i=0) and t-2 occupied classes (eta_i=1). The bounded internal original quotient D=(d_ij) is integral, nonnegative and symmetric. For clean representatives, all row counts are exact. Write f_i=z_i-b and K=s-t^2-1+ub=r+2u-3. The clean equations and the off-diagonal two-step bound (equations (1),(2) of the previous note) give
    sum_j d_ij=b+f_i-eta_i,
    sum_j d_ij*f_j=K+u(f_i-eta_i),
    (D^2)_ij+eta_i*eta_j<=z_i+z_j-t (i!=j).
The surplus sum and split ledger, with bounded errors divided by q and integer locking, yield
    F=sum_i f_i=s-1-t-t*b=2(u-1),
    sum_i f_i(f_i-1)=Q(u)=2r(r+1)+2.
Sum the weighted row equations using symmetry and the ordinary row equations. This gives
    sum_i eta_i*f_i=(b-u+1)F+Q(u)-tK+u(t-2)=t-2.
If x,y are the vacancy f-values, then x+y=F-(t-2)=-2r and
    (x+r)^2+(y+r)^2+sum_occupied f_i(f_i-1)=2.
All terms are nonnegative integers. The two possible patterns are:
 A. Both vacancies equal -r; exactly one occupied class has f=2 and exactly one has f=0, the rest f=1. Indeed the sole occupied anomaly could otherwise be -1 but this cannot yield sum t-2 across t-2 occupied classes.
 B. The vacancies equal -r+1,-r-1; every occupied class has f=1, since f(f-1)=0 and their sum is their count.

In either case the two vacancy surpluses sum to 2(b-r)=t. The off-diagonal two-step bound says the corresponding entry of D^2 is zero. By symmetry and nonnegativity no row can have positive entries into both vacancy classes.

## 3. Pattern A: a single zero class is insufficient

The anomalous f=2 row meets at most one vacancy, so choose a vacancy row not meeting it. Let n,l0,l1 be its counts of vacancy, zero and one neighbors (with multiplicity). Its two row equations give
    n+l0+l1=r+u,
    l1=r(n-u+1)+2u-3.
If n>=u, then l1>=r+2u-3 while capacity is at most r. If n<=u-2, then l1<=2u-3-r<0. Hence n=u-1, l1=2u-3, l0=r-2u+4.

The unique zero class has total row degree b-1=2r+u-1 and weighted sum K-u=r+u-3. If N0 is its vacancy count, its weighted sum is at most 2(2r+u-1)-(r+2)N0 because all other deviations are <=2. Thus
    (r+2)N0<=3r+u+1.
Since r>4u-6, N0<=3. But symmetric reciprocity requires N0>=l0=r-2u+4>3. Contradiction.

## 4. Pattern B: no integer upper-vacancy row exists

Use the vacancy with f=-r+1. All occupied deviations equal one. Since no row can meet both vacancy classes, its n vacancy neighbors have a single deviation -r+k, k in {-1,1} (choose either if n=0); let l be the occupied count. The equations become
    n+l=r+u+1,
    l=r(n-u+1)+3u-3-k*n.
Subtracting gives
    0=ru-2u+4-(r+1-k)n.
The right side strictly decreases with n. At n=u-1 it is
    r-3u+5+k(u-1)>=r-4u+6>0,
and at n=u it is
    4-3u+ku<=4-2u<0.
There is no integral n. This contradiction includes self- and mutual-vacancy entries, so no additional matching assumption is needed.

Both patterns are impossible for sufficiently large q. This proves the theorem using actual graph structural necessities, not just a hypothetical quotient.

## Scope

The new theorem is conditional on the near-projective shifted degree histogram. It is not the root, not a regular-witness exclusion, and does not establish universal forbidden orders for each offset. No explicit uniform q threshold is supplied for the unit extraction, and no comprehensive literature novelty claim is made. Six auxiliary Lean declarations are in regular/DoubleGapTwo.lean; check actual pinned compiler receipt before claiming acceptance. Full graph-level proof is mathematical, not kernel-formalized.

Exact local audit: 193 fixed u values (8..200), 41495 scalar factor checks, 2666681 zero-vacancy row checks, 2666681 zero capacity checks, 5333362 upper-vacancy row checks. 193 genuine C4-free atlas controls (179 irregular), 19536 partitioned two-step path bounds including 3922 nonempty tight cases. Both replays match byte-for-byte. Audit tests arithmetic and general path capacity, not existence of the asymptotic graph witnesses. Source SHA256 703acc6b4523854ae8e36bdaa6ea3ed9ccae11f7f01cc2de0d99b23a3531193f; result SHA256 5756551c1f7715a5dd5860fff3c03871e8c11c68f8b4960575a8efd878bd4e35.
