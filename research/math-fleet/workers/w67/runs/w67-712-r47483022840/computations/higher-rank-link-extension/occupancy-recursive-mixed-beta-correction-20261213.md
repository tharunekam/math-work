# First-order beta correction for recursive mixed-fibre gap-one clocks

Disjoint lower construction; root IN_PROGRESS. Retain the previous mixed-occupancy clock construction and its exact support-class survival integral I_s=integral_0^1 (1-u^(s-1))^s (1-u^s)^(q-s) du, for non-forced mixed children of support s>=2. Write a=s-1, X=1-u^a, Y=u^a(1-u). Then 1-u^s=X+Y, X,Y>=0. The nonnegative binomial expansion gives X^s(X+Y)^(q-s)>=X^q+(q-s)X^(q-1)Y (when q=s the correction is zero). Integrating gives

I_s >= B_a(q,0)+(q-s)[B_a(q-1,a)-B_a(q-1,a+1)],

where B_a(n,m)=integral_0^1 u^m(1-u^a)^n du = (1/(m+1))*product_{j=1}^n (aj)/(aj+m+1). The latter follows by integration by parts (boundary terms vanish for n>0) and B_a(0,m)=1/(m+1). The correction is strictly positive when q>s, since its integrand is positive on (0,1). Thus this improves the previous beta product at every support class q>s with positive non-forced mass. The resulting rational bound is explicit for all r>=3,q>=2; capacity joins extend to arbitrary k>r. This is not an unrestricted exact density formula.

Directed implementation at scale 10^30: lower-round both B_a(q,0) and B_a(q-1,a), upper-round B_a(q-1,a+1), clamp their difference at zero; the difference is a valid lower bound since the true integral difference is nonnegative. Sum with the previous exact support word masses and divide by q^r-q, downward. Same q values, no search or claimed global optimality. The executable replay also independently integrates the original polynomial over 231 small (s,q) cases by exact integer coefficients and common denominator, and reproduces every predecessor lower floor before accepting the new strictly larger floors. No full kernel verification of this analytic theorem or unrestricted root.
