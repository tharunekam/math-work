# Almost-all prime-square roots: simultaneous exclusion of central divisors

Independent lane, 2026-12-08. This is an elementary quantitative restriction on possible composite residuals, not a proof of A154258 or either infinite child. It does not use the foreground's whole-shell witness search or any finite spoke census.

## Exact divisor counting theorem

Let X >= 3, 1 <= B < X, 0 <= H <= X/2, and let D be any finite set of nonzero even integers of magnitude at most B. Define

    A(d) = sum_{g | |d|} tau(g)/sqrt(g),
    T = floor((H^2+B)/X).

Among integers m in [X,2X] with m odd, call m exceptional if, for some d in D, there is an odd positive factorization m^2+d = a*b with |a-m| <= H and a+b != 2m. If T=0 the exceptional set is empty. Otherwise its size is at most

    12 sqrt(X*T) (1+log T) sum_{d in D} A(d)
    <= 12 (H+sqrt(B)) (1+log X) sum_{d in D} A(d).

This counts integers, not just primes, and does not assume independence of different offsets or factors.

Proof. Set t=(a+b)/2-m and l=|a-b|/2. Because a,b and m are odd, t,l are integers. The exact identities are

    2 a t = (a-m)^2 + d,
    l^2 = 2 m t + t^2 - d.

As a>=X-H>=X/2 and |d|<=B<X, t>-1, hence t>=0. By exceptionality t!=0 and t<=T. Also T<=X under the stated assumptions. For fixed t,d the second identity determines m uniquely from l>=0. Since m<=2X, t<=X and B<X, l^2<=6Xt. Modulo t we need l^2=-d. If R(t,d) counts roots of this congruence modulo t, the number of possible l is at most R(t,d)(sqrt(6X/t)+1).

For any nonzero d, prime-power root counting and CRT give

    R(t,d) <= 2 * 2^omega(t) * sqrt(gcd(t,|d|))
           <= 2 tau(t) sqrt(gcd(t,|d|)).

Indeed modulo p^k, if v_p(d)>=k there are p^floor(k/2) roots. Otherwise the valuation must be even, say 2e, and division by p^(2e) gives at most two unit roots for odd p, at most four for p=2, each with p^e lifts. For an odd prime, the difference of squares and the fact that the sum and difference of two unit roots cannot both be divisible by p establish the bound two. For 2, if x,y are odd then one of x-y and x+y has valuation exactly 1 (except the trivial equality case, which also satisfies the conclusion); any unit root is congruent to y or -y modulo 2^(k-1), hence there are at most four. The k=1 case is immediate.

Write G=|d|. Bound sqrt(gcd(t,G)) by sum_{g|t,g|G} sqrt(g). Then tau(gv)<=tau(g)tau(v), and the elementary divisor sums

    sum_{v<=Y} tau(v) <= Y(1+log Y),
    sum_{v<=Y} tau(v)/sqrt(v) <= 2 sqrt(Y)(1+log Y)

follow by summing ordered pairs of positive integers with product at most Y and bounding harmonic sums by integrals. Therefore

    sum_{t<=T} tau(t) sqrt(gcd(t,G))/sqrt(t)
      <= 2 sqrt(T)(1+log T) A(d),
    sum_{t<=T} tau(t) sqrt(gcd(t,G))
      <= T(1+log T) A(d).

Summing the possible l over t bounds the number of roots m by (4 sqrt(6 X T)+2T)(1+log T) A(d), which is <=12 sqrt(XT)(1+log T) A(d). Union bound over d proves the theorem.

## Uniform subexponential central band for the full H2 shell

Let S be the eligible Fibonacci shift set, and D_B=((S-S) intersect [-B,B]) with only nonzero even displacements retained. The previously established logarithmic stabilization / sharp dictionary theorem (862b1f7c66c6ecc49cca70504ef9d74cbb0d2ca4, 4e50dcd354897a2fdda0794e03af95ac56531884) gives |D_B|=O((1+log B)^4). The new exact divisor count above is independent of that theorem; only the following application uses this cardinality bound.

For B>=e^4, A(d)<=exp(21 sqrt(log B)). To see this, use its multiplicative expression and majorize each local sum by the infinite series (1-p^(-1/2))^(-2). Its logarithm is at most 7/sqrt(p). Split the distinct prime factors of |d| at y=log B. Those <=y contribute sum 1/sqrt(p)<=sum_{k<=y}1/sqrt(k)<=2sqrt(y). There are at most log B/log y prime factors >y, contributing at most sqrt(y)/log y <=sqrt(y). The bound follows, including d=+/-1.

Fix 0<alpha<1 and, on the dyadic interval [X,2X], choose B=floor(exp((log X)^alpha)), H=floor(X exp(-32 sqrt(log B))). For sufficiently large X the exact theorem applies and shows that the number of exceptional INTEGER roots is

    O((H+sqrt B)(1+log X)(1+log B)^4 exp(21 sqrt(log B)))
      = o(X/(log X)^M) for every fixed M>0.

Indeed the H term has the decaying factor exp(-11 sqrt(log B)), which dominates every fixed logarithmic power, and the other term is X^o(1). By the prime number theorem, the same exclusion holds for a relative-density-one proportion of odd prime roots in every sufficiently large dyadic interval.

Consequently, simultaneously for every eligible original offset h0 of the complete open H2 shell and every eligible shift h whose residual m^2+d with d=h0-h satisfies 0<|d|<=B, the residual has **no divisor in [m-H,m+H]** unless d is a negative square. In the negative-square case the only possible unordered factorization having a factor in this band is the symmetric pair m-sqrt(-d), m+sqrt(-d), and both are in the band for sufficiently large X. This follows from t=0 in the exact identities. The center d=0 at prime m is m^2 and has the single obvious nontrivial factor m.

In particular, if a nonsymmetric near-square candidate is composite, its least prime divisor is <m-H for sufficiently large X: it is <=sqrt(m^2+d)<m+H, and the entire central band is excluded. The complementary cofactor exceeds m+H/2 for sufficiently large X because (m^2-B)/(m-H) = m+H+(H^2-B)/(m-H) and H^2>B. If the least divisor is very small this complementary factor need not itself be prime. The statement is about divisor gaps, not a claim of semiprimality or existence of a prime residual. It can coexist with the earlier inner-window composite obstructions and any distant prime witnesses. A central-divisor-only proof strategy therefore cannot resolve the remaining pointwise prime-existence condition.

No Lean kernel acceptance of this theorem is claimed. The exact bound is applicable to other finite menus D without using Fibonacci stabilization. The remaining unrestricted H1/H2 and A154258 are OPEN.
