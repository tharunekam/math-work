# Independent direct witnesses through 10^18

The original twenty-five masks leave 1,371,970 denominators in 10^15<p≤10^18, and the divisor search returned and validated an exact (x,a,b) for each. The computation used 32 distinct offsets with successful witnesses, and trial prime divisors at most 997. Each offset selects x=(p+m)/5 and u=gcd(55692,(m+1)/5), then tests the divisors of x induced by t|u and d|(p+m)/(5u). This uses both exact original congruences. It does not consult a Type-I tuple list.

The quotient can exceed the maximum safe JavaScript integer in this interval. The revised implementation uses an integer quotient in BigInt, two base-2^26 limbs for small-prime trial division, and BigInt for the corresponding actual divisors and all final witness checks. Its output in the first shard agrees exactly with the previous independent implementation.

Run one shard with `node multi-offset.mjs canonical-R2.lean LO HI`. The compact receipt records counts and examples for all ten shards, [m,gained,fixed,single-prime,product] per tested offset, and their sum. All seven types of p modulo 19 retain their exact previous meaning. This is an independent integer audit of the finite weighted-divisor result; a kernel verdict requires its corresponding Lean file and checker.
