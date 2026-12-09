# An all-index exclusion for integer slopes through 19 at n = 1,322,164

Write p_m for the one-based m-th prime. Fix n = 1,322,164 and p_n = 20,868,473. For every integer m ≥ 1 and every integer 1 ≤ s ≤ 19, the equality p_m+p_n = s(m+n) fails. This is a statement about the four registered slopes and all smaller positive slopes. The original proof of the complete counterexample is attributable to Khai-Hoan Nguyen-Dang.

## Finite part

A plain segmented sieve enumerated all 40,000,000 consecutive primes from p_1=2 to p_40,000,000=776,531,401. For each index m it evaluated the exact integer remainder (p_m+p_n) mod (m+n). All 40,000,000 remainders were nonzero. The distinguished ordinal was checked during the same pass. The minimum of p_m+p_n−15(m+n) was 781,960, attained at m=235,526 and p_m=3,278,837.

A separate combinatorial prime count verifies the result without scanning forty million ordinals. If p_m+p_n≤s(m+n) at some m≤U, then m≤π(s(U+n)−p_n). Iterating this upper bound for s=15 reaches zero in 41 strict decreases, which eliminates all s≤15. For s=16,17,18,19 the certified first crossings and the descending count from 40,000,000 leave 18, 342, 0 and 158 individual candidate indices respectively. All 518 candidates are resolved by comparing both π(y−1) and π(y) with m, where y=s(m+n)−p_n. Equality needs π(y−1)<m≤π(y). The four ascending and descending endpoint tests and the complete sign changes are included in the data.

## All larger indices

Dusart proved p_m > m(log m + log log m − 1) for m≥2. For m≥40,000,000 we have log m>87/5 and log log m>14/5. To see the numerical lower bounds using integers, bound exp(1) by 68/25 using its sum through degree six, 1957/720, and a geometric upper bound 8/(7·7!) on the remaining positive tail. Direct powering gives (68/25)^87 < 40,000,000^5 and (68/25)^14 < (87/5)^5. Monotonicity of log establishes both inequalities at every admissible m. [Dusart, Mathematics of Computation 68 (1999), 411–415](https://www.ams.org/mcom/1999-68-225/S0025-5718-99-01037-6/)

It follows that p_m > 96m/5. For the largest slope, 19(m+n)−p_n = 19m + 4,252,643. Their difference at 40,000,000 is 3,747,357 and grows with m. Therefore p_m+p_n is strictly greater than every s(m+n) in the stated range throughout the tail.

## Elementary Lean companion

DyadicPrimeTail.lean uses only the bound primorial(X)≤4^X from Mathlib. The product of the primes in (2^k,X] dominates (2^k) to the power of the number of these primes. Comparison of powers gives kπ(X)≤2X+kπ(2^k). Starting from π(1024)=172, seven further integer bounds prove π(2^40)≤65,209,088,355. Substitution at X=19(m+n)−p_n then yields the slope-19 inequality for every m≥1,304,186,019,744. This file is independent of Dusart. Its explicit cutoff is larger than the cutoff in the published analytic argument.

The full positive-index statement above is a written proof with executable finite certificates. The fresh three-file stock acceptances on the canonical submission branch apply to W854's original 850-step bounds. The companion Lean sources and the 40-million ordinal computation have separate verification records.
