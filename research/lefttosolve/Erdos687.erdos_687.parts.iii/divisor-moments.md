# Exact divisor data below a fixed fraction of the interval length

Consider the zero-residue sieve on the integers from 1 through H, with all primes through x, where √H ≤ x < H. Give each integer unit mass. Its survivors are 1 and the primes in (x,H]. A divisor moment at d is the total mass at multiples of d.

Choose D ≤ H and let Q count the pairs of distinct primes p < q ≤ x with D < pq ≤ H. If Q ≥ 1 + π(H) − π(x), there is a nonnegative integer mass distribution on the same interval with zero survivor mass and exactly the original moment ⌊H/d⌋ for every x-smooth d ≤ D. This includes every squarefree divisor of the primorial in that range.

Pair each survivor s injectively with one eligible pair (p,q). Remove one unit of mass at s and pq, and add one unit at p and q. Unique factorization makes all removed composite sites distinct, and the survivor sites are disjoint from them. For d = 1 the mass balance is immediate. For 1 < d ≤ D with prime factors at most x, d does not divide s. The only such divisors of pq are p and q since d < pq. Each of those divides exactly one added prime. Each trade therefore preserves every specified moment. The Lean lemmas semiprime_trade and semiprime_trades encode the single-trade identity and its finite sum.

## A range with enough pairs

Fix 1/2 < a < 1 and 0 < c < 1. Put x = ⌊Hᵃ⌋ and D = ⌊cH⌋. Count just the prime pairs with

    H/x ≤ p < √(cH),     cH/p < q ≤ H/p.

They satisfy p < q ≤ x and D < pq ≤ H. The prime number theorem, uniformly in this range because H/p ≥ √H and c is fixed, counts the possible q as (1−c+o(1)) H/(p log(H/p)). Partial summation of the prime number theorem then gives

    ∑_{H/x ≤ p < √(cH)} 1/(p log(H/p))
       = (1+o(1))/log H · ∫_{1−a}^{1/2} dt/[t(1−t)]
       = (log(a/(1−a))+o(1))/log H.

For the partial summation, approximate the prime sum by the integral of du/[u log u log(H/u)]. On the summation interval log u and log(H/u) are both comparable to log H, so the relative PNT remainder is uniformly o(1), including after integration against the derivative of 1/[u log(H/u)]. The substitution t = log u/log H gives the stated limits.

Consequently Q ≥ ((1−c) log(a/(1−a))+o(1)) H/log H. There are (1+o(1)) H/log H survivors. Whenever (1−c) log(a/(1−a)) > 1, enough pairs exist for all sufficiently large H. For example, a = 4/5 and c = 1/4 give (3/4) log 4 > 1. Here H is asymptotic to x^(5/4), and the divisor level reaches one quarter of the interval length.

This rules out a positive survivor bound at that scale from those exact moments alone in the class of arbitrary nonnegative masses. Interval-specific structure, further moments or support constraints may distinguish the original integer interval from its reweighted model. This does not resolve Erdős 687(iii).

## Finite verification

Running `python verify_trades.py` checks every smooth d ≤ D by summing the reweighted mass on its multiples. At (H,x,D) = (1024,256,256), 160 pairs are available for 119 survivors and all 256 moments agree. At (100000,10000,25000), 9,624 pairs are available for 8,364 survivors and all 23,204 smooth moments agree.
