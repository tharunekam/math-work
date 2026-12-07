# Simultaneous leading and trailing decimal agreement

For k≥1 let E_k(x) count n≤x for which n and C(n) have the same decimal length and the same first and last k digits (both words having length at least 2k). With α=9/(100 log 10),

    E_k(x) = x (log x)^(−1+α+o(1)).

In fact E_k(x) ≫_k x (log x)^(−1+α)/log log x. Thus arbitrary fixed precision at both ends of the decimal representation admits infinitely many inputs. Neither these statements nor the construction assert exact equality.

Use W, u(p)=10D(p)/p, A(l)=∏_{p|l}u(p), and L=log log x as in `decimal-growth.md`. The simple upper bound follows from C(n)<10n whenever the positive decimal lengths agree. For the lower bound, choose a finite initial set of odd primes excluding 5, each with exponent 1, whose concatenated factors and exponents have at least k digits. For instance, use as many of 3,7,11,13,… as needed. Let S be the integer given by its first k decimal digits and let c=(S+1/2)/10^k. For all l below we require the chosen primes and exclude all other primes at most their largest, as well as 2 and 5. This changes harmonic-product mass by only a fixed positive factor.

Keep ε fixed with 0<ε<β/4, β=2/25+α. Use Y=x^(1/100); omit also all primes in [(log x)^(β−2ε),(log x)^(β+2ε)]. Their reciprocal sum is Oε(1) by partial summation or Mertens. The same product law of mass 1/(lA(l)) from `decimal-growth.md` has partition sum asymptotic up to constant factors to (log x)^α. The variance of log A(l) is O(L) and its expectation is βL+Oε,k(1): changing the fixed seed and deleting this interval changes bounded-weight prime sums by Oε,k(1). Moreover E log l ≤ fixed_seed_constant + ∑_{p≤Y} log p/p ≤ (2+o(1))log Y for large x. Consequently the simultaneous conditions l≤x^(1/10) and |log A(l)−βL|≤εL retain a fixed positive proportion of the mass by Markov and Chebyshev.

Put u₀=20. For each retained l, define v=1/(c u₀ A(l)). There is an integer j satisfying 2≤10^j v≤20. Define p₀=sqrt(10^(j+2)/v). This lies between sqrt(5)·10^j and sqrt(50)·10^j, away from both decade endpoints, and p₀ is bounded above and below by fixed positive multiples of A(l). On that decade V(p)=10D(p)/p²=10^(j+2)/p². Choose a fixed relative interval about p₀, small enough that V(p)/v is uniformly as close to 1 as desired. For sufficiently large x all such p are in the interval omitted from l, exceed the fixed seed, and differ from 2 and 5. The prime number theorem gives

    ∑_{p in this interval, p prime} 1/p² ≫_k 1/(A(l) log A(l)).

For each selected p put T=x/(lp²). Take all primes r in a fixed small relative interval about 5·10^h, where the decade index h is chosen to place this interval within [T/100,T]. This can be done uniformly: one of the points 5·10^h lies in [T/20,T/2], so a sufficiently small fixed relative interval about it lies in the required range. Then u(r) is uniformly close to 20 and r exceeds Y and 2p. Impose the unit residue

    r ≡ (lp²−10)^(−1)   modulo 10^k.

The inverse exists because l and p are coprime to 10. The prime number theorem for arithmetic progressions at the fixed modulus 10^k gives ≫_k T/log x choices of r for all sufficiently large x, uniformly for the finitely many invertible classes and the displayed proportional intervals.

For n=lp²r one has W(n)/n=A(l)V(p)u(r). The two relative intervals can be chosen once for k so that n/W(n) lies in the open interval (S/10^k,(S+1)/10^k), centered at c. Since the prescribed initial blocks do not change, C(n)/W(n) is in the corresponding half-open interval with the same first k digits. Therefore the lengths and first k digits agree. Since r has at least k digits eventually and its exponent is 1, C(n)≡10r+1≡lp²r=n (mod 10^k). This gives the last k digits.

The square prime p is the only repeated prime; r is the largest prime, so the triples give different n. Summing gives

    E_k(x) ≫_k x/log x · ∑_{l retained} 1/(l A(l) log A(l))
            ≫_k x (log x)^(−1+α)/log log x.

The constant may depend on the full chosen digit precision k, including the fixed modulus in the prime number theorem. The exponent is an asymptotic with k held fixed. This construction specifically uses one nonterminal exponent 2, all others 1, and a terminal prime r of exponent 1.
