# A uniform estimate for a prime-divisor prefix with a variable threshold

For fixed C≥1 and integer k≥0 set θ_t(d)=Ctd [log(2td)]^k, where t≥2. Give each prime p an independent geometric valuation V_p with P(V_p≥j)=p^(−j) for j≥0. Starting at d=1 and scanning primes in increasing order, stop if the next prime exceeds θ_t(d). At an allowed p multiply d by p^(V_p). The probability that this process reaches a product at least X, for X≥2, is at most

    O_(C,k)(log(2t)/log X).

The same bound holds for independent Bernoulli bits of means 1/p, and for the existence of such a prefix when all primes up to a fixed lower cutoff are omitted. Increasing an exponent only helps. Given a successful path after the lower cutoff, any extra earlier selected primes pass the test, since they are smaller than its first selected prime and θ_t is nondecreasing. They increase the product at all subsequent steps.

## Stopping at a crossing or a failure

Write T=log(2t)>1, L=log X. At the end of the prime scans through y set

    M(y) = log(∏_(p≤y) p^(V_p)) − A(y),
    A(y) = ∑_(p≤y) log(p)/(p−1) = log y + O(1)   (y≥2).

The estimate is Mertens' weighted prime sum; replacing 1/p by 1/(p−1) has bounded total cost. The centered process is an integrable martingale since E V_p=1/(p−1). Stop at the prime where the running product first reaches X or after testing the last permitted prime, whichever happens first. For fixed X the number of scans is bounded by the number of primes at most max(2,θ_t(X)). Whether another prime is allowed is determined by the present product and the next deterministic prime. Thus the stopped martingale has expectation zero. If θ_t(d) lies between two primes on a failed path, then A at the last tested prime equals A(θ_t(d)) exactly. An empty set of tests has sum zero.

At failure with final product d<X,

    M ≥ −T − k log(T+log d) − O_C(1).

At a crossing p from d<X to d′=d p^v≥X one has v≥1 and p≤θ_t(d), so

    M ≥ max(log d, L−log p) − O(1)
      ≥ (L−T−k log(T+L))/2 − O_C(1).

The second inequality follows by averaging the two arguments of the maximum and using log p ≤ log d + T + k log(T+L) + O_C(1). If L exceeds a sufficiently large fixed multiple of T, where that multiple may depend on C,k, the crossing lower bound exceeds L/4. By taking that multiple larger one absorbs the absolute constants. Otherwise the desired probability bound is immediate by increasing its implied constant.

First bound the failure deficit using d<X. Expectation zero then gives the preliminary crossing estimate for threshold exp(u), uniformly over u>0,

    P(cross exp(u)) ≤ min(1, C₁[T+1+log(T+u)]/u).

Increase C₁ to cover small u. To refine this inequality, put H=log d on failed paths, and H=0 on crossing paths. Failure with H≥u>0 entails an earlier crossing of exp(u) in the same unrestricted scan. Consequently

    E[log(T+H)] ≤ log T + ∫₀^∞ P(cross exp(u))/(T+u) du
                 ≤ log T + O_(C,k)(1).

On (0,T) use the bound 1. On (T,∞) the integrand is at most a fixed multiple of [T+1+log(2u)]/u², whose integral is bounded uniformly in T≥log 4. Substituting this expectation in the failure deficit and using the crossing lower bound gives P(cross X)·L/4 ≤ T+O_(C,k)(1+log T), proving the estimate. This argument only uses the ordinary weighted prime sum; it does not assume a distributional law for the terminal prefix.

A second route uses Pomerance and Weingartner's bound for smooth members of the variable-threshold family. [On primes and practical numbers, Proposition 1](https://math.dartmouth.edu/~carlp/PW072320.pdf)
