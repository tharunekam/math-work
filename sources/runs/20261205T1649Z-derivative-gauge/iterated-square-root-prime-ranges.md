# Successive square-root prime ranges have negligible mass in a fine window

Let X=prod_p (1-1/p)^{B_p} with independent Bernoulli bits of means 1/p. For every fixed real 0<x<1, range ratio B>1 and requested exponent A>0, there are constants c>1 and L>c^2 such that the following holds. Put U_0=H, U_j=c sqrt(U_(j-1)), and stop at the greatest k with U_k>=L. Then
    Pr( |X-x|<=1/H and every [U_j,B U_j] for 1<=j<=k contains a mark )
       <<_(x,B,A) 1/(H (log H)^A).
The same bound applies to a finite prime prefix, counting marks actually present. Additional selected primes are unrestricted. No rational approximation or differentiability assumption on x is used. At a point with positive finite density in the window, the conditional probability of occupying all these ranges tends to zero with the stated logarithmic saving.

## Deletion and the remaining interval

Write w(t)=-log(1-1/t). Before deleting any marks, log X belongs to I_0=[log(x-1/H),log(x+1/H)] of diameter O_x(1/H). After deleting one selected prime from each of the first j ranges, log of the retained product lies in the deterministic interval
    I_j=I_0 + sum_(1<=s<=j) [w(B U_s), w(U_s)].
Choose L large enough that U_(j-1)/U_j=U_j/c^2>=2B throughout the occupied ranges, so they are disjoint. For t>=2, |w'(t)|=1/[t(t-1)]<=2/t^2. Consequently w(U_s)-w(BU_s)<=2/U_s, and sum_(s<=j) 1/U_s<=2/U_j. Also diam(I_0) U_1=o(1). For H sufficiently large, when j>=1 one has diam(I_j)<=5/U_j, with constant independent of both j and c.

Fix the new retained log-product value z at step j+1. Any deleted p must satisfy z-w(p) in I_j, with U<=p<=BU where U=U_(j+1). The inverse derivative is bounded by (BU)^2. The possible p therefore lie in an interval of length at most 5 B^2 c^2 for j>=1. The first step instead gives length O_(x,B)(c^2); it occurs only once. Restoring p has odds 1/(p-1)<=1/(U-1).

## An elementary prime sieve at each step

Let q be the product of finitely many small primes and set rho=phi(q)/q. Every interval of real length D contains at most rho D+2q integers coprime to q: cover it by complete blocks of q consecutive integers and the two endpoints. Once L>q, all eligible primes are coprime to q. Choose q with 5 B^2 rho <2^(-A-2), possible since the partial Euler products tend to zero. Choose c so large that 2q/c^2 <2^(-A-2) and then choose L>=max(q+1,2Bc^2,4). For j>=1 there are at most theta c^2 prime candidates, with theta=2^(-A-1). The first range costs only an additional constant. No independence between these candidate counts is assumed.

For one prime the deletion equality is exact on every measurable event: the mass of a configuration with its p-bit forced to one equals 1/(p-1) times the mass of the corresponding configuration with that bit forced to zero. Count all choices of one marked prime per occupied range; every original hit is counted at least once. At each step sum these odds for a fixed retained configuration, and then drop the forced-zero condition. The disjoint future mark ranges are unaffected. Iterating and bounding the final retained probability by one gives
    Pr(event) <= C_(x,B,c) (theta c^2)^k / prod_(s=1)^k (U_s-1).
Because the scales decrease by a factor at least two and end at U_k>=L, prod U_s/(U_s-1) is bounded in terms of L uniformly in k. From U_s^2=c^2 U_(s-1), prod U_s = c^(2k) H/U_k. Also U_k<(L/c)^2. Finally U_s=c^2 (H/c^2)^(1/2^s), hence k=log_2(log H)+O_(c,L)(1). The probability is thus O_(x,B,A)(theta^k/H), which implies the displayed estimate.

One can also stop at a growing scale (log H)^M for any prescribed M>0. Use the same sieve with requested saving A+2M+2, and stop at the largest k with U_k>=(log H)^M. Then U_k=O((log H)^(2M)) and k=log_2(log H)-log_2(log log H)+O_(c,M)(1). The two extra logarithmic powers absorb the resulting fixed power of log log H. The original H^(-1)(log H)^(-A) bound follows while every occupied ring goes to infinity with H.

If the widths are allowed to shrink with c, no prime sieve is needed. Namely, for any prescribed c>1 choose B=1+epsilon sufficiently close to one that diam(I_j)<1/[(B U_(j+1))^2] at all sufficiently large H. This follows by retaining the factor epsilon in the bound for w(U_s)-w(BU_s). At all steps after the first there is then at most one integer candidate. The resulting exponent is 2 log_2 c.

The event imposes one mark in every indicated range. This upper bound alone does not control the complementary configurations or settle the existence of a positive derivative.
