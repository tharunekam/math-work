# Subexponential one-sided full-shell prime-displacement obstruction (independent W47 lane)

Scope: actual H2 of #220573; the result constrains short-window searches, not distant witnesses and not a proof or counterexample of H2. This uses the exact algebraic stabilization at 862b1f7c66c6ecc49cca70504ef9d74cbb0d2ca4, not a new finite-cover model. No Lean acceptance is asserted.

## Theorem

Fix 0<a<1/5. Set L=log X and B=floor(exp(L^a)). There is a delta>0 such that, for each sufficiently large X, outside O_a(X/L^(1+delta)) prime roots X<m<=2X, every eligible representation of ANY shift m^2+u (u in S, no restriction on u) with |p-m^2|<=B must have

    d=m^2-p=h-u

in one exceptional signed squareclass, which depends on X but not on m, u or h. If there is no exceptional class, no such witness exists. In particular, unconditionally on EVERY large dyadic interval there is a choice of one side of m^2, common to the entire interval, such that for a relative-density-one proportion of prime roots ALL eligible inputs simultaneously have no prime summand on that side within B. On arbitrarily large dyadic intervals BOTH sides have this property. Under GRH for Dirichlet L-functions the two-sided statement holds on every sufficiently large interval for every 0<a<1/4. One may replace B by exp((log m)^a) by using L=log(2X) in the radius and conductors; constants and estimates are unchanged.

## Uniform character estimate with one possible exception

Set Q=4 exp(L^a). The classical zero-free region and Landau–Page theorem give absolute c_P>0 such that at most one primitive real character of conductor <=Q has a real zero beta>1-c_P/log Q. Fix c_1<c_P/4 and call a character exceptional at scale Q only if beta>1-c_1/log Q. For all other primitive nonprincipal quadratic characters of conductor q<=Q the following bound is uniform for any fixed b>a, b<g<1 and exp(L^b)<=t<=exp(L^g):

    |psi(t,chi)|/t <= O(exp(-c L^eta))

for some c,eta>0 depending on a,b,g, not q or t. Here psi(t,chi)=sum_{n<=t} Lambda(n)chi(n).

Details: apply the usual truncated character explicit formula with T=max(Q, exp(sqrt(log t))), rounded to a good height in [T,T+1]. The zeros up to height T have real part <=1-c_2/log(q(T+2)): for nonreal zeros this is the classical zero-free region, and for real zeros it follows from the absence of a real zero >1-c_1/log Q (decrease c_2 if needed). By the functional equation the corresponding distance from 0 gives sum_{|Im rho|<=T}1/|rho|=O(log^2(q(T+2))) via the usual local zero-count bound. The same estimate bounds the constant at s=0 in the explicit formula (or use the version with (t^rho-1)/rho). The truncation error is O(t log^2(qtT)/T), up to harmless polynomial logarithmic factors; half-integer t suffices, and changing t by <1 costs O(log t). Consequently

    psi(t,chi)/t << (log(qtT))^C [ exp(-c_2 log t/log(q(T+2))) + 1/T + 1/t ]

for an absolute fixed C. Indeed log(qT)=O(L^a+sqrt(log t)), so log t/log(qT) >> min(L^(b-a), L^(b/2)). All logarithmic factors are powers of L and absorbed by the exponential decay. The same estimate holds for theta(t,chi)=sum_{ell<=t prime}chi(ell)log ell after removing prime powers, which contribute O(sqrt(t)log^2 t). Partial summation now gives

    sum_{exp(L^b)<ell<=exp(L^g)} chi(ell)/ell=o(1)

uniformly. For example the integral is bounded by O(exp(-c L^eta) log L), plus endpoint terms.

Classical inputs: Davenport, Multiplicative Number Theory, chapters on the zero-free region and explicit formula for psi(x,chi), especially §§14,19–20 in the 1980 edition; Montgomery–Vaughan, Multiplicative Number Theory I, ch. 11; Landau–Page theorem as stated in the Park City analytic number theory lectures, https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/Parkcitylectures.pdf (p.21). The proof retains the exceptional possibility, rather than applying Siegel–Walfisz outside the polylog conductor range.

## Elementary upper sieve

For any signed integer d with |d|<=B, a nonnegative square (including 0) gives no prime m^2-d in the range for sufficiently large X, by factorization. Otherwise its signed squarefree kernel gives a unique primitive quadratic character of conductor <=4|d|<=Q. Ignore the one exceptional character, if present. Put w=exp(L^b), z=exp(L^g), so w>B. For primes ell<=w forbid only zero for m. For w<ell<=z forbid zero and all roots of x^2=d modulo ell. The latter forbidden residue count is 2+chi(ell), since ell>|d| and ell is odd. Both m and m^2-d exceed z. The character estimate and Mertens give the total reciprocal forbidden weight mu=(2g-b)log L+O(1). Thus the product of surviving proportions is <=exp(-mu)<<L^(-2g+b).

To justify this upper bound without an unproved independence assumption, use inclusion-exclusion truncated at the least even integer K>=100 log L. CRT intersection counts for squarefree products q are X nu(q)/q+O(nu(q)). The total error is O((K+1)(1+3z)^K)=X^{o(1)}; the elementary symmetric tail is <=sum_{j>K}mu^j/j!=O(L^-10), since mu<=3 log L+O(1). Bonferroni therefore bounds the number of m in (X,2X] with m and m^2-d both prime by O(X/L^(2g-b)), uniformly in every nonexceptional d.

## Exact union and exponent

The previously proved stabilization gives |(S-S) intersect [-B,B]|=O(log^4(B+2))=O(L^(4a)). Thus the total number of prime roots having even ONE eligible near witness with nonexceptional d is O(X/L^(2g-b-4a)). Choose b>a and g<1 sufficiently close to a and 1 respectively that 2g-b-4a>1; this is possible exactly for the asserted open range a<1/5. For instance with e=(1-5a)/8, take b=a+e, g=1-e. Then delta=1-5a-3e>0. Divide by pi(2X)-pi(X)~X/L. No union over unbounded target offsets is needed, because the dictionary is already stabilized.

If an exceptional character exists, all d with that primitive character have the SAME signed squarefree kernel (the fundamental discriminant determines it uniquely). In particular all have the same sign. On the opposite side every displacement is nonexceptional or zero, hence excluded for every root outside the small exceptional set. If there is no such character, both sides are excluded. This is unconditional and does not say the exceptional squareclass actually supplies primes.

## Arbitrarily large good scales, and the GRH refinement

For arbitrarily large Q there is no character satisfying the stricter exceptional condition. Proof: if a given Q is bad with zero beta, set Q'=exp(2c_1/(1-beta))>Q^2. The old character is still primitive of conductor <=Q' and is Page-exceptional there since 2c_1<c_P, but is NOT stricter-exceptional there since 1-beta=2c_1/log Q'. Any other stricter-exceptional character at Q' would contradict Page uniqueness. This supplies arbitrarily large good Q regardless of whether the original bad scales are bounded. Because Q=4 exp((log X)^a) ranges continuously through all large Q, the preceding two-sided conclusion holds on arbitrarily large dyadic intervals (X may be real).

Under GRH the standard estimate psi(t,chi)=O(sqrt(t) log^2(qt)) (primitive nonprincipal chi) replaces the previous character estimate. For any fixed b>0 the uniform exponential decay for t>=exp(L^b) now holds regardless of a<1, since log(qt) is only a power of L. The identical Bonferroni and dictionary union gives 2g-b-4a>1 whenever a<1/4, by choosing b near 0 and g near 1. No exceptional class exists under GRH.

This strengthens the full-shell polylogarithmic almost-all theorem in 862b1f7c: the radius is subexponential and the one-sided result applies throughout all sufficiently large dyadic intervals. The earlier CRT/Linnik exponent 1/5 on an unbounded sequence is distinct (both sides on explicitly prescribed congruence classes, no density assertion). The present unconditional all-interval result does not discard the exceptional character, and the conditional 1/4 exponent is not unconditional. Neither result establishes eligible prime existence for every n, so A154258, H1 and H2 remain OPEN.
