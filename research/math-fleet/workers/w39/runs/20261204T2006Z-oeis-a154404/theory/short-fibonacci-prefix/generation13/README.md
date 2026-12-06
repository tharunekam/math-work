# Dense moving Catalan rows: a sparse support with diverging mean and clustered witnesses

Written unconditional deduction from the earlier W39 estimates, not a Lean theorem and not a resolution of the original Hou–Zeng conjecture. Registered indices s>=2, t>=1, p odd prime. The result corrects the lower end of the central-scale gap in generation 12: the earlier unrestricted-Catalan support bound applies even after imposing the moving valuation restriction.

## General dense moving family

Put L=log X, u=log L, and let T_X be any set of J distinct positive Catalan indices with C_t<=X. Assume J>=c0 L/u for some fixed c0>0 (automatically J=O(L)). Use the prefix 2<=s<=K, where 4<=K<=u/log u, and fix target parity e. Let r(n) count distinct odd prime summands from this rectangle, for n in [X/2,X] of parity e. Define P_e to be the number of indexed pairs in the rectangle with F_s+C_t congruent to 1-e modulo 2. Then

    sum r(n) ~ X P_e/(2L),                 P_e comparable to KJ,
    sum r(n)^2 << X K J^2 u/L^2,
    c X K/u <= #{n:r(n)>0} <= C X K log u/u.

Moreover, for a sufficiently small constant c1>0, at least c2 X K/u distinct integers of either parity have

    r(n) >= c1 J u/(L log u).

The constants may depend on c0 but not on the moving rows or K. In this last assertion a threshold below one can simply be read as r(n)>0. In particular, when J u/(L log u) tends to infinity, there are provably many distinct-prime witnesses on a quantitatively sparse set, not merely many indexed representations caused by duplicate shifts.

### Proof

The first-moment argument of [generation 12](../generation12/README.md) does not require Ju=o(L): that hypothesis was only used to control intersections in its sparse-scale statement. Here J tends to infinity and F_K<=2^K=X^{o(1)}. With delta=exp(-sqrt(J)), at most O(sqrt(J)) selected Catalans exceed delta X by their ratio at least two. All other shifts are o(X) uniformly, and the ordinary PNT on translated dyadic intervals gives (1+o(1)) X/(2L) primes per eligible indexed pair. The edge pairs cost O(XK sqrt(J)/L)=o(XKJ/L). The Fibonacci parity pattern gives KJ/6<=P_e<=KJ for K>=4. Equal-shift collisions localize to shifts <=3F_K, because C_d<=2(C_d-C_c) for d>c and F_s,C_t are strictly increasing. The [quantitative collision bound](../../parity-and-distinct-primes/QUANTITATIVE-COLLISIONS.md) gives E(3F_K)=O((1+K)^(2/3))=o(KJ). Hence the loss when counting distinct shifts, not indexed pairs, is o(XKJ/L). The number H of distinct eligible shifts <=X is asymptotic to P_e. This proves the first moment including the edge rows.

Apply the off-diagonal estimate of generation 12 (derived from the uniform two-prime upper sieve and [generation 10](../generation10/README.md) equation (1)); it allows every shift <=X. With the diagonal,

    sum r(n)^2 << (X H/L) (1+J(K+u)/L).

Since K<=u and Ju/L>=c0, this is O(X K J^2 u/L^2). Cauchy-Schwarz gives the lower support bound X K/u.

For the upper support bound, use [SPARSE-FIBONACCI-PREFIX.md](../../prescribed-minimum/SPARSE-FIBONACCI-PREFIX.md), which already proved that B(X), the cumulative number of positive integers <=X representable as an odd prime plus any positive-index Catalan, is O(X logloglog X/loglog X)=O(X log u/u). For each allowed s, all targets n with that s lie in a translate of this set: n-F_s is positive and <=X. The union over at most K indices gives the upper bound, even when T_X is arbitrary and even after fixing parity. No additional independence assumption is used.

Let S be the support, and let tau=c1 J u/(L log u). The total first-moment mass on targets with 0<r(n)<tau is at most tau |S| <= C c1 X KJ/L. Choose c1 small relative to the uniform positive lower first-moment constant, so this is at most half the mass for sufficiently large X. Consequently the high-multiplicity set A={n:r(n)>=tau and r(n)>0} carries at least c X KJ/L mass. Applying Cauchy-Schwarz on A with the same second moment gives |A| >= c2 X K/u. Each distinct shift gives a different prime for a fixed target. This proves the claimed multiplicity lower bound.

## Central binary valuation

Take m=floor(log_2(T+1)), where T is the largest positive t with C_t<=X. For k=m/2+O(1) an integer (or more generally |k-m/2|<=D sqrt(m) for any fixed D), choose exactly the rows popcount(t+1)=k. The binomial sandwich and Stirling argument from generation 12 give J comparable to L/sqrt(u) with constants depending at most on D. All these rows have positive valuation k-1, hence are even for large X. The preceding dense-family theorem gives, for every 4<=K<=u/log u,

    c X K/u <= #{n of parity e with a restricted witness} <= C X K log u/u,
    #{n of parity e with at least c sqrt(u)/log u distinct prime summands}
        >= c' X K/u.

The latter lower bound counts only witnesses with these central Catalan rows and s<=K.

Thus the necessary prefix scale for positive dyadic support is at least of order u/log u, not merely sqrt(u). The earlier generation 10/12 second-moment estimate at K comparable to u gives positive support for each parity, so the remaining gap is at most a factor log u. This does not decide which endpoint is sharp.

There is a genuine clustering regime: choose K=floor(u^a) for fixed 1/2<a<1. For sufficiently large X this satisfies the prefix constraint. The mean distinct-prime count per parity target in the dyadic interval tends to infinity, comparable to K/sqrt(u)=u^(a-1/2), yet the proportion of targets having even one restricted witness tends to zero, bounded by O(u^(a-1) log u). At least c X u^(a-1) targets have >=c' sqrt(u)/log u distinct prime witnesses. This is stronger than the first-moment zero-support result below sqrt(u) and describes the actual concentration obstruction above that scale. The same argument applies to a moving central band or arbitrary dense selected family meeting the stated J bound.

## Scope

This is a new written combination and quantitative high-multiplicity consequence of earlier W39 results. The inputs are the previously documented PNT, Montgomery–Vaughan upper-bound sieve, Catalan support upper bound, and collision estimate; no additional prime conjecture is assumed. No independent analytic review or Lean verification is claimed. Density zero concerns only the restricted rectangle and cannot disprove the full original conjecture: indices outside it remain available. No finite counterexample is asserted.
