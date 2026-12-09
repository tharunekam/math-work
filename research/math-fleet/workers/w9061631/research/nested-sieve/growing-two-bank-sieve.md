# The first nested condition on all integers, and both conditions on primes

Write t=log log X. Two uniform bounds follow by the same arithmetic large-sieve argument as in [the reverse-only proof](growing-reverse-sieve.md).

- The number of positive integers n≤X with no positive s,d such that d divides sn+1 and 5s divides d+1 is at most X exp(−t²/500) for all sufficiently large X. No primality, input progression, or mask hypothesis is needed.
- The number of primes p≤X, p≡1 modulo 5, that satisfy both registered universal nested exclusions is at most X exp(−t²/200) for all sufficiently large X. Imposing the registered base and masks can only shrink this set.

These are analytic upper bounds for exceptional inputs. They do not resolve all individual residual primes.

## First branch

Fix s=1,…,k with k=floor(t/100). Let y be the largest divisor of sn+1 coprime to 5. Since gcd(s,sn+1)=1, y is a unit modulo 5s. Each positive divisor d of y in the residue class −1 modulo 5s yields a first-branch witness. Conversely any divisor of sn+1 in that class is automatically coprime to 5 and so divides y.

For a surviving input, the set of divisor residues of y is a proper subset of (Z/5sZ)^×, since it contains 1 and omits −1. At each s fix its stabilizer H_s. The stabilizer-growth lemma gives at most [(Z/5sZ)^×:H_s]−2 prime factors outside H_s, counted with multiplicity. The sum of allowances is at most 3k², just as in the reverse-only argument. For a large sieving prime q outside H_s modulo 5s, the residue n=−s⁻¹ mod q is a forbidden root with a possible bounded exception. Hitting it means q divides y, since q>5. The first-branch roots for different s≤k are distinct for q>k: inversion is injective on the nonzero classes. This fact is expressed in `NestedTwoBankRoots.lean`.

Every local subgroup has index at least two, giving total sieve dimension κ≥k/2. The original proof uses no primality root zero here, and no partition of n by an input modulus. There are exp(O(k(log k)²)) subgroup strata, since each first-branch unit group has size at most 5k. Apply the same uniform Siegel–Walfisz estimate on moduli 5s≤5k for q between exp(k⁴) and X^(1/(20k²)), and group exceptional roots by at most 3k² distinct primes as before. With the same j! gain, the leading logarithmic saving k t/2 exceeds all costs by more than t²/500. In particular the finite search cutoff in s can grow as slowly as (log log X)/100 in this assertion.

## Both branches

For prime inputs p≡1 modulo 5 use in addition the reverse bank d=5j−1 (1≤j≤k) and its input classes modulo lcm(5,D). If a first-bank root −s⁻¹ coincided with a reverse root −d modulo q, one would have sd≡1 modulo q. Since 1<sd<5k²<q for the sieve primes, this is impossible. Both root types are nonzero. Thus, apart from at most 6k² exceptional primes, the primary prime input avoids zero and both sets of roots. The zero root is valid after disposing of p≤sqrt(X). The sieve dimension is at least 1+k.

The quantitative proof uses Y=exp(k⁴) and z=X^(1/(40k²)). The exception product m is again at most X^(3/20); at every exceptional q there are at most 2k choices of a nonzero root. The expected log of the squarefree denominator is now O(2k log z), which is still o(log(X/m)). The lower bound on the logarithm of the Euler product is κ(t−6 log k−log 40)+O(1) by uniform Siegel–Walfisz at the 2k moduli ≤5k. In a union of the two banks the number of reduced classes per family is O(k²), with absolute constant. Counting all strata still costs exp(o(t²)). The assignment sum is now bounded by

    (6k²+1) (4e k t/(6k²))^(6k²).

Its logarithm is at most (0.0006 log(200e/3)+o(1)) t² < (0.0032+o(1)) t², versus the sieve saving (0.01+o(1)) t². The claimed 1/200 bound follows after summing all strata and adding p≤sqrt(X).

## Finite checks

The independent program `check-two-banks.py` directly enumerates all divisors for 60,000 (n,s) pairs with 1≤n≤5000, 1≤s≤12. For every failure it recovers the actual stabilizer and verifies the multiplicity bound. Exactly 387 input integers remain after those twelve finite first tests in that interval. The same program checks 1,955 reduced prime/divisor pairs in the reverse bank, of which 768 have a reverse witness at that d. It replays all 13,032 candidate roots at 543 large primes with twelve multipliers and twelve divisors, checking pairwise disjointness across the banks.

The asymptotic argument in this file is a written proof; the local finite root lemmas and their native validation are tracked independently.
