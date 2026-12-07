# An odd-parameter exclusion when the second largest distinct proper order is at most 28

Suppose that odd k > 1 satisfies the base-three Fermat congruence for N = k⁴ + 1. The earlier two-distinct-proper-orders certificate shows that, if the second largest distinct proper local order is at most 28, the small-order product P and largest proper order E belong to six explicit pairs. At least one odd prime of exact order E divides N / (2P).

All local orders divide k⁴. In each of the six cases the least common multiple of E and the orders of the primes of P is squarefree, so it divides k. For each prime p of P the residue k is one of the four fourth roots of minus one modulo p. Combine these conditions with the necessary classes 1, 5, 19 and 23 modulo 24 from the odd-octic argument. The cases give 16 or 64 pairwise disjoint residue classes each.

Set R = (k⁴ + 1) / (2P). A prime of exact order E in R divides the greatest common divisor of R and 3ᴱ − 1. Modular exponentiation computes this gcd while keeping every intermediate reduction bounded in size by R. Through 10¹⁸ all 8,121,795 case entries have gcd one. Thus there is no odd solution in that range with second largest distinct proper order at most 28. The three cases involving both small primes have no admissible parameter in the range even before the gcd calculation.

Reproduce the certificate on a 64-bit platform with GMP using the following commands in this directory.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic second-order-filter.cpp -o /tmp/second-order-filter -lgmpxx -lgmp
python3 second-order-parameter-range.py /tmp/second-order-filter 1000000000000000000
```

The independent replay in replay-second-order-range.cpp writes k = Ft, enumerates every accepted residue of (t) directly at each small prime and tests the original Fermat congruence with exponent k⁴.

The direct run agreed on all six case counts and found zero passing parameters. Its complete result is in second-order-range-direct.json.
