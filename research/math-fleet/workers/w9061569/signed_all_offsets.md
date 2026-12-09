# All-offset strengthening of the signed degree-class capacity obstruction

This addendum strengthens the preceding three-degree separation from c>=3 to every nonnegative integer H2 offset, with exact finite counts and no rounding of the masses. It concerns entire degree-histogram families of actual potential witnesses, not universal forbidden orders.

Use the finite signed capacity inequality from signed_class_capacity.md:

    R_H <= h(N-1-D(mu-1)) + sqrt(h K V),
    U^2 <= N(S^2+Q+2ab R_H),

for a degree class H, disjoint T, nonnegative weights w=a*1_H-b*1_T, K=N-2-d(d-2), V=sum(g-mu)^2, S=sum w, U=sum g*w, Q=sum (g-1)w^2.

## Exact family

For any integer t>=328000 divisible by 5, put

    N = 10 ceil((t^2+28t/5)/10) = t^2+28t/5+r,
    0<=r<=9.

Prescribe degrees t,t+2,t+4 with counts N/10,N/2,2N/5. These are integral, their degree sum is tN+13N/5 (even), and the elementary maximum-degree bound (t+4)(t-1)<=N-1 holds. The mean is mu=t+13/5 and V=41N/25. The minimum is d=t and K=38t/5+r-2<=8t.

For the high class H of size h=2N/5, N-1-(t+4)(mu-1)=r-37/5<=2. Since V/h=41/10, the capacity inequality gives

    R_H/h <= 2+sqrt((41/10)K) <= 2+t/100,
    R_H/N <= 4/5+t/250.

Here sqrt((41/10)K)<=sqrt(164t/5)<=t/100 follows exactly from t>=328000.

Take w=4 on H, -1 on the low class T, and 0 on the middle class. Then

    S/N = 3/2,
    U/N = 3t/2+32/5,
    Q/N = 13t/2+191/10.

The exact signed inequality, divided by N^2, requires

    (3t/2+32/5)^2 <= (9/4)N+13t/2+191/10+8 R_H/N.

But the left minus the right without the capacity term equals

    t/10+1093/50-9r/4 >= t/10+161/100.

After subtracting the capacity upper bound 8(4/5+t/250), the difference is at least

    17t/250-479/100 > 0.

Contradiction. No such actual C4-free graph exists for any t in the stated range.

## All nonnegative degree-only tests pass

Take tau=t+16/9. The low class contributes zero, middle and high contributions use squared numerators (2/9)^2 and (20/9)^2. As in the earlier waterfill theorem, F_tau bounds U^2/(S^2+Q) for every nonnegative weight vector:

    F_tau=(t+16/9)^2+N[(1/2)(2/9)^2/(t+1)+(2/5)(20/9)^2/(t+3)].

The exact slack is

    N-F_tau = [405 r t^2 + 810 r t + 385 r
                +18 t^3 -3334 t^2 -7284 t -3840]
                /[405(t+1)(t+3)] >0.

For t>=328000 the r terms are nonnegative, 18t-3334>=1, and t^2-7284t-3840>0. Hence the old nonnegative degree-only tests strictly pass. This is not a claim that some particular leave passes every leave-dependent cut.

## Correct H2 orders for every offset

For each fixed integer c>=0, take unbounded t divisible by 5 with t congruent to c modulo 2, and put k=t-c. Then k is even, minimum degree t>=k, and

    (k+c+1)^2=(t+1)^2 <= N < (t+3)^2=(k+c+3)^2.

Indeed the two differences are 18t/5+r-1 and 2t/5+9-r respectively. Thus the histogram is excluded at infinitely many genuine H2 orders for every offset, including c=0,1,2. It is not an exclusion of all graphs at any order.

The limiting proportions on degree excesses (c,c+2,c+4) are (1/10,1/2,2/5); alpha=2c+33/5 and beta=c+13/5. The high class's limiting leave degree is zero. The prior nonnegative waterfill optimum is 2c+50/9, below alpha-1=2c+28/5 by 2/45. The signed test with a=4,b=1 exceeds its limiting threshold by 1/10. Therefore the separation persists under o(1) perturbations of the proportions.

The exact audit checks the finite inequalities and H2 placement. A separate Lean candidate formalizes the finite scalar contradiction and rational slack polynomial, not the graph-level theorem. The root remains open.
