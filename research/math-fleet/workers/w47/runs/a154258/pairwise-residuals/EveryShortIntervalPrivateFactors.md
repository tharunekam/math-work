# Local multiplicative independence on every polynomial-length interval

Fix θ,η>0 and a≥0. Let L=log(2X). For every X≤w≤2X and X^θ≤H≤X put
```
log Y = (log H) log log L / ((a+1+η)log L).
```
Take any deterministic set D of at most C L^a distinct nonnegative shifts of size at most Y. In EVERY interval [w,w+H], all but O_{a,θ,η,C}(H L^(−η/2)) integers n satisfy the following simultaneously for all x∈D: the largest prime factor of n−x is bigger than Y and divides no other n−z, z∈D. The residuals are therefore multiplicatively independent. If θ>1/3, the largest prime factors moreover all have exponent one, so the residuals generate an integral direct summand of the positive rationals. The second statement also holds with the explicit additional exception O(C L^a X^(1/3)/L^(2/3)) in the general interval.

For the full A154258 grid of distinct eligible shifts up to Y take a=2. Both parities have ≍(log Y)² distinct shifts, by the two separated Fibonacci index intervals. The claim is simultaneous on the full unrestricted distinct-shift set, so imposing the parity and positivity requirements afterwards preserves it. For the smaller family of shifts up to exp(b√L) one can use a=1. D may vary with X,w,H. None of these bounds presupposes the universal prime conjecture.

## The smooth-divisor argument is local

It suffices to bound the number of n in the specified interval for which r=n−x is Y-smooth. Choose U=H/Y. For large X we have 1<U<r. Multiply the prime factors of r one at a time until their product d first reaches U. Then U≤d≤UY=H. Counting all such divisors overcounts the exceptional inputs. Every d≤H divides at most 2H/d members of any interval of length H, giving the bound
```
2H ∑_{d≥U, P⁺(d)≤Y} 1/d
    ≤ 2H U^(−δ) ∏_{p≤Y}(1−p^(−1+δ))^(−1).
```
Write v=log U/log Y=(log H)/(log Y)−1 and choose δ=(log v)/(log Y). The elementary Euler-product bound in AlmostAllPrivateLargestFactors.md gives log(product)≤log log Y+O(v), uniformly in these ranges. Thus the exceptional fraction for one shift is at most exp(−v log v+log log Y+O(v)). Here v log v=(a+1+η+o(1))log L, log log Y≤log L and v=o(log L). Summing over C L^a shifts proves the claimed logarithmic saving. Distinct positive prime factors larger than Y cannot divide any nonzero difference of two shifts.

## Unit valuations in every interval longer than the elementary cubic barrier

For a fixed shift, bound all square divisors p² with p>Y. Split at Z=(X L)^(1/3). The primes Y<p≤Z account for O(H/Y + Z/log Z), summing H/p²+1 with Chebyshev's upper bound on π(Z). If p>Z, write r=m p². Then m≤3X/Z². At fixed m the interval for p has length O(H/√(mX)), because r≥X/2. Even counting every integer in this interval gives O(X/Z² + H/Z) pairs after summing over m. Combining the ranges gives
```
O(H/Y + X^(1/3)/L^(2/3))
```
per shift. The second error is power-saving relative to H for every fixed θ>1/3. The first is smaller than any inverse power of L relative to H. Outside the combined exception, each largest prime supplies a private unit coordinate, so the valuation matrix has an identity minor and the subgroup splits integrally.

In particular the earlier positive-proportion actual-prime matching result on every interval H≥X^0.525 can be intersected with this conclusion. On each such interval a positive proportion of inputs of either specified parity have the previously established macroscopic prime matchings and, simultaneously, private unit factors for every admissible shift up to the stated Y. The largest factors in the small-shift family are only asserted to divide those residuals.
