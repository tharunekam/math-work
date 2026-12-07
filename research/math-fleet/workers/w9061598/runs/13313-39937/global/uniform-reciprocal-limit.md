# Uniform reciprocal tails and the infinite limiting problem

Let n be an even unitary perfect integer. Write U for the odd primes having exponent exactly one in n, and R for the odd primes of exponent at least two. Write k=|R|. Then for every real s>0,

    sum_{q in U} (q−1)^(−s)
        ≤ (1−2^(−s))^(−2) product_{r in R}(1−r^(−s))^(−1).

This bound uses only the number and the sizes of the repeated primes. It has no dependence on the exponent of 2, the odd exponents, or the number of simple primes.

For every simple q, either q+1 has no simple odd prime divisor, or choose any one such divisor p. In the latter case p<q, since q is odd and the odd part of q+1 is ≤(q+1)/2. There can be at most one simple q with p dividing q+1: two such source factors would put p² in σ*(n)=2n, contrary to simplicity. Thus the chosen edges partition U into descending chains, or equivalently into chains from a minimal vertex to increasing primes. At their bottoms b, every odd prime in b+1 is in R. This follows because b+1 divides 2n and odd primes of n are in U or R. Hence b+1=2^v product r^e_r with v≥1 and e_r≥0. Distinct bottoms give distinct tuples by unique factorization. Along a chain q_0=b, q_1,… one has q_i−1 ≥ 2^i(b−1). Sum the geometric s-powers along each chain. Since b≥3, b−1≥(b+1)/2. Summation over every possible nonnegative exponent vector, including nonexistent bottoms, gives precisely the displayed constant.

For example s=1/2 gives a uniform square-root tail for all registered ranks. For T≥2,
    sum_{q in U, q≥T} 1/q ≤ T^(s−1) (1−2^(−s))^(−2) (1−3^(−s))^(−k)
whenever 0<s<1. This follows from 1/q ≤ T^(s−1)(q−1)^(−s). The same bound applies to the tail of sum log(1+1/q). No independence of prime events or numerical primality assumption enters the argument.

There is also an elementary integer rate. For x≥2 let j=floor(log₂(x+1)). At most (j+1)^(k+1) exponent tuples can occur for bottoms b≤x; each coordinate is at most j. Each chain has at most j+1 vertices up to x by the doubling of q_i−1. Consequently the number of simple prime divisors ≤x is at most (j+1)^(k+2). The dyadic shell [2^h,2^(h+1)−1] has at most (h+2)^(k+2) such primes. For d=k+2, h+2≥4d implies ((h+3)/(h+2))^d≤4/3: expand and bound binomial coefficients by d^i, or induct on d in (N−d)(N+1)^d≤N^(d+1). The shell majorants decrease by at least a factor 2/3. Thus for J+2≥4d the reciprocal tail at 2^J is ≤3(J+2)^d/2^J. Both formulas hold uniformly when the repeated bases vary, provided their number is bounded.

## Consequence for the registered 13313/39937 H1

If its proposed uniform binary exponent bound fails, take actual solutions n_j with a_j=v₂(n_j) tending to infinity. Pass to a diagonal subsequence on the exponent of every odd prime. For each prime the exponent can be arranged to be eventually a fixed integer, or to tend to infinity. At most sixteen primes can be eventually repeated. Let R∞ denote this finite set, separating those with eventual finite exponent e_r and those with exponent tending to infinity. Let P be the primes eventually present at exponent exactly one. All repeated primes outside R∞ escape to infinity uniformly in the following precise sense: within any fixed finite interval the only repeated primes for large j belong to R∞. Their number is at most sixteen. Their non-unit contributions to the log-abundancy therefore vanish.

Use the uniform reciprocal tail to pass to the limit in the simple-prime product. The binary factor 1+2^(−a_j) tends to one. Unitary perfection therefore gives the exact infinite product identity

    product_{p in P}(1+1/p)
        = 2 / product_{r in R∞, e_r finite}(1+1/r^e_r).

Every positive moment sum ∑_(p in P)(p−1)^(−s) converges with the same uniform bound by finite truncation. The simple set P must be infinite. Otherwise its product, together with the finitely many fixed odd repeated prime powers, would be the unitary abundancy 2 of an odd integer. No odd integer can have this property: for an odd unitary perfect integer all factors p^e+1 are even, and v₂(2m)=1, so m has exactly one prime-power component; then (p^e+1)/p^e<2. The empty integer m=1 has abundancy one.

For each p in P every odd prime factor of p+1 lies in P∪R∞, since those factors divide every sufficiently late n_j. Every q in P occurs in at most one p+1 with p in P, and only to the first power. For every r in R∞ with finite eventual exponent e_r, the combined r-adic valuations of factors p+1 over p in P sum to at most e_r, by applying the valuation bound to finite subsets. This gives an infinite forest with the same uniqueness and root restrictions and the rational product above. If all r in R∞ have bounded exponent, only finitely many bottoms can use any r in their successor. Therefore either infinitely many distinct Mersenne primes belong to P, or P contains an infinite rising chain p_i | p_(i+1)+1. If one repeated exponent diverges, the bottom classification instead permits powers of that repeated prime in infinitely many terminal successors.

These implications use the entire k≤16 branch, not just the isolated rank-five and rank-six numerical cases. To close the registered H1 it suffices to exclude the infinite rational-product forest with its inherited fixed local data. The existence of an abstract limiting forest alone is not claimed to construct integer solutions. Counts such as 37 and 59 cannot by themselves exclude this limit. The highest remaining obstruction is the possible infinite stable simple set, even on the two finite repeated-support ranks.