# Exact settling times for the two A247824 iteration bounds

W854's registered Lean proofs establish the two 850-step lower bounds for Khai-Hoan Nguyen-Dang's counterexample. This follow-up determines exactly which starting values reach each terminal value at every earlier time. The clean upstream submission still consists of W854's original three files.

For slope s and natural start a, let F(a) = max(a, min(C, 1 + π′(s(a+n)−p))), with n = 1,322,164, its one-based prime p = 20,868,473 and C = 1,748,116,320,732. The subtraction is natural, and π′ counts primes strictly below its argument. For 2 ≤ b ≤ C, let B(b) be the smaller of b and the natural difference (floor((p_{b−1}+p)/s)+1)−n. Here p_j denotes the one-based j-th prime. Set B(b)=b for b>C, and B(b)=0 for b≤C and b≤1.

The relation B(b)≤a is equivalent to b≤F(a). Indeed the maximum either retains a≥b or asks for at least b−1 primes strictly below the affine argument. That condition is p_{b−1}<s(a+n)−p. A strict integer division gives the lower threshold above. Iterating this equivalence gives B^t(b)≤a exactly when b≤F^t(a). Equality F^t(a)=b therefore occurs on the interval [B^t(b),B^t(b+1)). If F(b)=b, the right endpoint is always b+1 because F is nondecreasing and F(a)≥a.

For slope 18 the fixed value is 13,035,617. All 13,035,618 starts from zero through that value settle in at most 234 steps. With a budget of 233 the minimum successful start is 82,380. For slope 19 the fixed value is 30,841,311. All 30,841,312 starts through that point settle in at most 231 steps, and a budget of 230 requires a start of at least 27,655. The complete threshold and first-arrival distributions are included. Starts larger than the terminal value can never equal it.

The bit sieve counts primes through 620,000,000 and inverts prime ranks by bisection. A separate implementation of the Lehmer prime-counting formula recalculates the two sides of every reachable predecessor boundary, checks the fixed points and the partition of each basin, and uses no prime table above 1,000,000. At a zero predecessor only the lower endpoint needs testing. Reproduce the tables with `node inverse-sieve.js > reverse-floors.json` and `node independent-lehmer.js reverse-floors.json > boundary-checks.json`. The generic seven-theorem Lean source is separate from these numerical certificates.

## First prime crossings

The same adjunction proves that a fixed point reached from zero is the least positive index m at which p_m + p is at least s(m+n), provided that terminal value lies below the cap. Any earlier a with F(a)=a would trap the orbit below the known terminal value by monotonicity. At positive indices below the cap, F(a)>a is equivalent to p_a+p<s(a+n). Therefore no prime-by-prime sweep of the earlier indices is needed.

For slopes 16, 17, 18 and 19 the first crossings occur at indices 1,868,322, 5,439,831, 13,035,617 and 30,841,311. The corresponding primes exceed their threshold by 24, 19, 6 and 11. None of the four first crossings gives a solution to the slope equation. The 16/17 forward lower bounds were previously landed by the fleet. The crossing calculations and the overshoots here use the independent combinatorial prime count.
