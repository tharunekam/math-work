# Why a fixed set of primes, even at unlimited exponents, misses real failures

Let P be any finite set of primes. For m>0, write S_P(m) for the largest divisor of m whose prime factors all lie in P (the empty product is 1). There are arbitrarily large square endpoints n, divisible by 360360 if desired, for which **every** shift 1 ≤ k < n satisfies

    2 τ(S_P(n−k)) ≤ k+2,

although the actual inequality τ(n−1) ≤ 3 is false. The assertion holds with the same predetermined prime set for *all* shifts at each constructed endpoint. There is no cap on the tested prime powers.

## Proof

Enlarge P to include 2, 3, 5, 7, 11 and 13; a bound for the enlarged smooth part implies the bound for the original one. Write s for its cardinality, M for its product and L for any integer ≥ log₂ M. Choose an even a ≥ max(4,s) so large that 2(1+aL)^s ≤ 2^a. Such a exists since the exponential eventually exceeds this fixed polynomial. Doubling a preserves the inequality: the polynomial increases by at most a factor 2^s, whereas 2^(2a)/2^a = 2^a ≥ 2^s. Thus n=M^a gives arbitrarily large square multiples of 360360.

If 1 ≤ k < 2^a, then for every p in the enlarged set, k < p^a, so v_p(k)<a=v_p(n). The valuations of n−k and k at p agree. Consequently S_P(n−k) divides k and τ(S_P(n−k)) ≤ τ(k). For every positive k we have 2τ(k) ≤ k+2: every proper divisor is at most floor(k/2), leaving at most floor(k/2)+1 divisors including k.

If 2^a ≤ k < n, then 0 < m=n−k < M^a ≤ 2^(aL). Each prime exponent in m is at most aL. Thus 2τ(S_P(m)) ≤ 2(1+aL)^s ≤ 2^a ≤ k. This second estimate is independent of how late a shift is chosen.

Finally n=x², x=M^(a/2)≥3. The four integers 1, x−1, x+1, and x²−1 are distinct divisors of n−1. Hence τ(n−1)≥4>3, even though S_P(n−1)=1. This is a family of actual non-witnesses for the original problem.

## What this rules out

The set consisting of every P-smooth divisor of m and the complementary divisor m/d for each such d has cardinality at most 2τ(S_P(m)). No proof can reject all large endpoints just by exhibiting too many distinct members of those sets, even when it adaptively chooses the shift, recognizes every power of every prime in P, and counts all those smooth divisors. The earlier fixed-finite-divisor and logarithmic divisor-size arguments do not themselves quantify over all powers of a fixed set of primes. The finite prefix CRT obstruction in [Hughes's stage-one notes](https://github.com/scottdhughes/erdos647-proof-chain/blob/be657cf1b89aebb98bbb8117f29c0456a8435ac6/docs/stage1_boundary.md) has different hypotheses.

A method that derives information about the remaining cofactor, uses other divisors, or enlarges P with the endpoint is outside this obstruction. Here the square structure already gives a way to detect the shift-one failure without factoring its cofactor. The quantified square obstruction above is now kernel checked: see [the complete Lean module](FixedPrimeAlphabet.lean) and [strict compiler receipt](FixedPrimeAlphabet.receipt.json). The formal construction chooses the equally valid base 360360 times the product of P; this gives all the required valuations and also handles the empty alphabet. It does not settle the root, and the numerical file certifies finite examples of the construction only.
