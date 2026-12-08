# Second-order expectation and uniform upper tail for the prime matching deficit

Written analytic mathematics; not Lean/stock acceptance. This follows the two locally archived manuscripts PrimeMatchingLimitLaw.md and PiecewiseTreeBicycle.md (December 8). It does not assume the all-divisor endpoint or the near-linear conjecture.

Let W(n,a) be the minimum number of slots starting at a needed to match each prime <=n with a distinct multiple. The shift a is uniform modulo the primorial. Put A_n=(n log n)^(2/3), Z_n=(2n-W(n,a))/A_n.

## Result

There are absolute c>0 and n_0 such that for n>=n_0 and all real t>=1,
    P(Z_n>=t) <= 2 exp(-c t^3).
Consequently, using the previously established Weibull limit P(Z_n>=t)->exp(-t^3/24) for t>0,
    E[(Z_n)_+^r] -> 24^(r/3) Gamma(1+r/3)    (every fixed r>0).
Moreover the constructive selective-repair bound in PiecewiseTreeBicycle.md gives E[(W(n,a)-2n)_+]=O(sqrt(n)). Thus
    E W(n,a) = 2n - 24^(1/3) Gamma(4/3) (n log n)^(2/3)
                      + o((n log n)^(2/3)).
This is a second-order expectation theorem, not just a weak limit. The numerical coefficient is about 2.575799.

## 1. A common singleton box

Fix integers n and H with A_n/2 <= H <= n/2 and n sufficiently large. Set L=2n-H, u=floor(H/4), J=[n-H+u,n-u) intersect Z, and h=|J|=H-2u. Take Q={primes p: n-u<=p<=n}. For all x in J and p in Q, 0<=x<p and x+p>=L. Hence if the first hit U_p=x, then p has exactly one hit in the L slots, at x. The U_p are independent uniform in [0,p) by CRT. For each p the event U_p in J has probability h/p, and conditional on the exact set of primes with this event the selected sites are independent uniform in J.

Let M count selected primes, mu=E M=h sum_{p in Q}1/p. Every matching at width L forces their singleton sites to be distinct. For each fixed active set of size m the probability of this condition is (h)_m/h^m if m<=h and 0 otherwise, with (h)_m=h(h-1)...(h-m+1). Therefore the no-collision probability is the exact Poisson-binomial mixture of birthday probabilities. For all m>=0 the conditional probability is at most exp(-m(m-1)/(2h)) (using 1-x<=exp(-x), with the zero case separate).

## 2. Uniform stretched-exponential upper tail

Huxley's classical short-interval PNT, in the range length >= x^(7/12+epsilon), implies |Q| >= c_1 H/log n uniformly for A_n/2<=H<=n/2 and large n. Indeed x=n-u is comparable to n, u is comparable to H and dominates n^(7/12+epsilon) for any fixed epsilon<1/12. For an explicit uniform version see Theorem 28.5, https://personal.science.psu.edu/rcv4/Vol3/Vol3.pdf#page=218 . We only use a lower bound in this range. Thus mu>=c_2 H^2/(n log n), tending to infinity uniformly. Also mu<=h: |Q|<=u+1 and min p>=n-u, so sum 1/p <= (u+1)/(n-u)<=1.

The ordinary Chernoff lower-tail inequality for a sum of independent Bernoulli variables gives P(M<mu/2)<=exp(-mu/8). For mu>=4 and m>=mu/2 we have m(m-1)>=mu^2/8. Hence
    P(W<=2n-H) <= P(no collisions in J)
       <= exp(-mu/8)+exp(-mu^2/(16h))
       <= 2 exp(-mu^2/(16h))
       <= 2 exp(-c_3 H^3/(n^2 log^2 n)).
The middle inequality uses mu<=h. This is independent of the edge graph or the behavior of smaller primes.

For 1<=t<=2n/A_n take H=min(floor(t A_n),floor(n/2)). Since A_n tends to infinity, H>=A_n/2 for large n and H>= t A_n/6. The event Z_n>=t implies W<=2n-H, and the displayed bound gives 2 exp(-c t^3) with c=c_3/216. For t>2n/A_n the event is empty. This proves uniformity even for very large deficits.

## 3. Integrability and the signed mean

For r>0 apply the layer-cake identity E[(Z_n)_+^r]=r integral_0^infty t^(r-1) P(Z_n>t) dt. The bound in section 2 dominates the integrand for t>=1 by an integrable function; below 1 use probability <=1. The preceding limit law then gives the limit r integral_0^infty t^(r-1) exp(-t^3/24) dt=24^(r/3) Gamma(1+r/3).

For the negative part it is essential not to deduce a positive-part estimate merely from an upper bound on E W. The construction in PiecewiseTreeBicycle.md specifically gives a random feasible width 2n+n R+T, where R is the number of deleted bicycle edges in the large-prime band (sqrt(n),n], and T is the nonnegative total repair-and-matching width of the remaining dyadic bands, including p=2. Its proof gives E R=O(n^(-1/2)), E T=O(sqrt(n)). Therefore (W-2n)_+ <= n R+T pointwise, and E[(Z_n)_-]=O(sqrt(n)/A_n)=o(1). Taking r=1 in the positive-part limit proves the stated signed second-order expectation.

No assertion of higher absolute moment convergence is made: this would require additional control of the upper width tail. The deterministic worst-case exponent and modular expansion conjecture remain open. The companion exact checker tests finite common-box identities and the birthday mixture; it is not a check of the analytic theorem. The two predecessor manuscripts are preserved in the locally verified erdos711-prime-limit.zip archive; remote recovery of that archive remains separate.
