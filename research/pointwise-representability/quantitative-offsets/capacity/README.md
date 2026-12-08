# How many distinct primes would a counterexample require?

Session `sess-20261208-2234-4020`. For each primitive residue class r modulo 8, take all distinct offsets S≤2²⁰ of the form α9ᵇ+β25ᵈ, with α,β in {1,4,16,64}, b,d≥0 and r−S equal to 1, 2 or 5 modulo 8. For any n>S with n≡r modulo 8, the positive remainder n−S has odd part congruent to 1 modulo 4. If it fails the two-square condition, it has a positive even number of distinct primes congruent to 3 modulo 4 occurring with odd valuation. Thus a counterexample needs at least 2N incidences across its N distinct remainders. Each such prime is coprime to n, since it cannot divide both restricted square roots.

For a prime p, its *capacity* is the maximum over n of the number of offsets for which p has odd valuation in n−S. Sort these capacities over primes congruent to 3 modulo 4. Any k distinct primes supply at most the sum of the largest k capacities. Computing capacities separately permits different, arbitrary n at different primes; their sum is an upper bound at each fixed n.

| Input class r | Distinct offsets N | Required incidences | Provably necessary primes k | Capacity of the largest k−1 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 196 | 392 | 37 | 391 |
| 2 | 269 | 538 | 43 | 534 |
| 3 | 140 | 280 | 25 | 277 |
| 5 | 196 | 392 | 37 | 391 |
| 6 | 251 | 502 | 41 | 500 |
| 7 | 92 | 184 | 20 | 182 |

Together with the existing independent kernel certificate verifying A308734 through 2²⁰, this gives an unconditional necessary condition for every primitive counterexample. A set of at least **20 distinct inert primes** must occur to odd valuation among its remainders. The counts concern primes dividing remainders, rather than prime divisors of the input.

## Exhaustion and independent checks

`capacity.py` sieves every inert prime through 2²⁰. Every larger prime has capacity at most one because all the distinct offsets lie within an interval of length at most 2²⁰. The smallest retained capacity in each row is at least three, so unknown large primes cannot increase any of the tabulated sums.

The Python implementation chooses the successive base-p digits of n. At depth e the matching offsets agree with n modulo pᵉ. On choosing the next digit, every offset outside the matching child exits with valuation exactly e and contributes precisely when e is odd. When a singleton remains one can choose an odd exit depth. For an unoccupied next digit the whole group exits; at even depth that cannot improve the maximum over occupied children. If p>N a digit missing in the most populous residue class modulo p² realizes its entire count with valuation one. The JSON records all of the largest capacities through the first k, with their primes.

`replay.cpp` generates the offset set again and follows the digits of each possible anchor offset, evaluating every first unoccupied digit and the terminal singleton. This visits every possible distinct contribution count. Its output gives r, N, k, the sum through k−1, and the sum through k. Both implementations reproduce the table using standard libraries.

    python3 capacity.py > small.json
    g++ -std=c++17 -O3 -Wall -Wextra -Werror replay.cpp -o /tmp/sun-capacity
    /tmp/sun-capacity > small-replay.txt

## Larger input range

For n above 160,000,000,000 the same argument allows every offset through that cutoff. The six capacities now establish the following bounds.

| Input class r | Offsets N | Odd-valuation incidences required | Necessary distinct primes | Largest k−1 capacities |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 755 | 1,510 | 66 | 1,506 |
| 2 | 975 | 1,950 | 82 | 1,948 |
| 3 | 471 | 942 | 52 | 937 |
| 5 | 755 | 1,510 | 66 | 1,506 |
| 6 | 910 | 1,820 | 77 | 1,817 |
| 7 | 308 | 616 | 40 | 612 |

Primes with capacity at least three must divide two differences from a common anchor. In `large.py` each positive difference d is tested using its gcd with the product of all other positive differences at that anchor. All prime divisors of these gcds are enumerated. A prime outside this list contributes at most two incidences and cannot enter the first k of any row. The smallest retained capacity in each row is at least four. The independent C++ version factors every positive difference and counts how many unordered pairs it divides. Three coincident offsets would give three such pairs. It computes individual occupancy and exact capacities for qualifying primes.

    python3 large.py > full.json
    g++ -std=c++17 -O3 -Wall -Wextra -Werror replay-large.cpp -o /tmp/sun-full-capacity
    /tmp/sun-full-capacity > full-replay.txt

This yields **at least 40** distinct obstructing primes for every primitive counterexample above the larger cutoff. Extending this to all putative counterexamples uses Lin's computation through 160,000,000,000 reported in [OEIS A308734](https://oeis.org/A308734). The fully independent kernel small-range verification supplies the corresponding conclusion of at least 20 without relying on that wider reported computation.
