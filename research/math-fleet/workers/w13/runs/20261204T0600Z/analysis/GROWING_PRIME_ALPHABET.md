# A growing prime alphabet still misses all-shift failures

Let L=log₂ n. There are arbitrarily large square multiples n of 360360 on which all smooth-part tests pass at every shift even when the alphabet includes **every prime up to sqrt(L log₂ L)/20**, with unlimited exponents. The actual endpoint fails at shift one. This quantitative conclusion is an ordinary proof reviewed independently; the related fixed-alphabet theorem is [kernel checked](FixedPrimeAlphabet.lean).

Take an integer b≥8 and y=2^b. Put θ₂(y)=Σ_{p≤y} log₂ p and s=π(y). On each dyadic block (m,2m], the product of its primes divides the middle binomial coefficient (2m choose m), which is at most 2^(2m). Summing the logarithms over blocks yields θ₂(y)≤2(y−1)<2y. The primes up to sqrt(y) contribute at most sqrt(y) to the count s; each larger one contributes more than b/2 to θ₂(y). As b≤sqrt(y),

    s ≤ sqrt(y)+2θ₂(y)/b ≤ 5y/b.

Give each eligible prime a depth inversely proportional to its logarithm:

    D = ∏_{p≤y} p^ceil(y/log₂ p),     n = D^16.

Every eligible p has p^v_p(n) ≥ 2^(16y). Moreover

    L ≤ 16(ys+θ₂(y)) ≤ 112 y²/b,
    log₂(1+L) ≤ 3b.

For the second inequality, 1+112y²/b ≤ y³ since y≥256 and b≥8. If 1≤k<2^(16y), then for each p≤y the valuation of n−k equals that of k. Its smooth part divides k, so twice its divisor count is at most k+2. At every shift 2^(16y)≤k<n, each exponent in n−k is at most L, so twice its smooth divisor count is bounded by

    2(1+L)^s ≤ 2^(1+3bs) ≤ 2^(1+15y) ≤ 2^(16y) ≤ k.

Finally L log₂ L ≤336y²<400y². Our claimed cutoff is therefore ≤y, and restricting the alphabet cannot increase its divisor count. These n are squares, hence have four distinct divisors of n−1 as in the fixed-alphabet proof. They are wheel multiples since y≥256. The factor p=2 alone gives n≥2^(16y), so n and its allowed prime cutoff both grow without bound.

## With a genuinely prime first predecessor

There is also an absolute c>0 such that the alphabet of all primes up to c sqrt(L log₂ L) can be tested at **every** shift while n−1 is actually prime and n−2 has at least eight divisors. The construction here uses the established polynomial bound for the least prime in a reduced progression ([Linnik](https://www.mathnet.ru/eng/sm6196); [Xylouris](https://doi.org/10.4064/aa150-1-4)). No new external axiom is used in any Lean source.

Keep the same y,D and B=D^16. Bertrand's postulate gives primes y<u≤2y and 2y<v≤4y. Use the unit class −1 modulo B and 1 modulo uv, and take its least prime p. Then n=p+1 is a multiple of B, while 2uv divides n−2. The least-prime theorem gives p≤C₀(Buv)^C₁ with absolute constants, so L≤C y²/b with an absolute C for all sufficiently large b. Here log₂(uv)≤2b+3; the bound is uniform in the selected outside primes. Therefore log₂(1+L)≤3b eventually. The same small- and large-shift proofs apply verbatim: what matters is the lower bound on each p-adic depth in n inherited from B, not equality n=B. Since L log₂ L ≤3C y² eventually, c=1/sqrt(3C) suffices. Finally n≥B guarantees unboundedness, n−1 is prime and 2uv supplies eight genuine divisors at shift two.

The alphabet grows along the exhibited endpoints; this is not a claim about all sufficiently large endpoints. A proof exploiting the rest of a cofactor, a faster growing prime range, or other cross-shift information is outside this obstruction. Infinite attainment with **both** first actual budgets satisfied would itself force infinitely many Sophie Germain primes on the wheel: n−1 is prime (it is not a square modulo 3), and (n−2)/2 is prime because the wheel makes v₂(n−2)=1 while τ(n−2)≤4. The least-prime theorem for one progression does not supply such a pair.
