# First moment for consecutive blocks of odd primes

The registered target is `Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1`. At every sufficiently large integer x, at least x/2 ordered pairs of cuts have positive index length and a sum strictly less than x. The prefix sum in the parent skips the prime 2. All estimates and indexing below refer to that exact convention.

* For the integer n with n^100 ≤ x < (n+1)^100, use primes p in (n^52,n^99]. Count terminal blocks of lengths 1 through floor((x−1)/p). Their distinct cut pairs meet the strict weight condition. The lower prime cutoff ensures enough predecessors.
* A bounded error for Σ(log p)/p gives weighted mass at least 24 log n−2C on (n^52,n^76] and 23 log n−2C on (n^76,n^99]. Dividing by the maximum logarithm on each interval gives limiting lower mass 24/76 + 23/99 > 53/100. Opposite endpoints use identical weights and prime sets.
* Subtract one per prime to remove integer floors. At most n^99 floors occur. This error and the use of x−1 fit in the margin above 1/2 for n large.
* The analytic bounded-error input is adapted from the Apache-2.0 PNT+ formalization, with project annotations removed. It is compiled as Mathlib-only Lean on the same upstream pins, then assembled with the two independent counting lemmas for the one-file submission.

The parent is reductions/Erdos358.erdos_358.variants.prime_set_density_representation.R3.lean, Git blob ff0ff43790d2ba7dddd793f303b0252500042977. The original target uses unweighted block multiplicity and a natural-number inequality. Kernel work is in progress.
