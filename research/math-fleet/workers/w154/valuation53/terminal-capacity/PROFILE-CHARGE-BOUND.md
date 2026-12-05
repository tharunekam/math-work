# Four prime profiles and the last unit of 53-adic charge

Suppose that n is unitary perfect and 53 is its unique repeated odd prime. Let a and e be the valuations of n at 2 and 53. If 4096 divides e and a is 2 modulo 4, the largest odd prime factor P of n exceeds 2^2054.

Assume P ≤ 2^B, where B = 2054, and put M = 2^B. Since P is odd, P+1 ≤ M. The [terminal bound](TERMINAL-CAPACITY.md) gives e ≤ 316489. The [twenty dyadic obstructions](../official-h4r3/receipts/47522606176-verified.json) exclude valuations 12 through 17 of e. Hence 262144 divides e and e = 262144. The binary component supplies no 53, so e equals the sum of v₅₃(p+1) over the ordinary primes (odd prime factors other than 53). Each summand is at most 358, and each ordinary component contributes at least one to the sum a of their 2-adic valuations. Thus a > 63.

## The four possible sets of known primes

The [canonical four-set reduction and proofs](../cyclotomic-suppliers/CYCLOTOMIC-SUPPLIERS.md) imply that at least one of the four sets C in the table below occurs. Those results and their small-prime classification are due to the credited upstream authors, including @ChristFollower873461, @cristian-frunze, @aroth01 and @Kay0k1. All four sets contain 3, 5, 7, 13, 127, 211 and 421. Their other four primes appear in the table. The [common-core calculation](CORE-SUPPLIER-BOUND.md) checks the two exceptional congruences on a and the vanishing binary 53 contribution.

Write W(C) = ∏ (p+1)/p over the set C. Every ordinary prime x outside C satisfies W(C)(1+1/x) < 2, hence x > W(C)/(2−W(C)). The floors of these four cutoffs are 27393, 38744, 114876 and 30407 in table order. Each C is closed under taking ordinary prime divisors of p+1, as direct factorization verifies. Mark as spent every ordinary prime dividing a core component q+1 and also 5, which the binary component supplies. A spent prime cannot divide a second component, since it occurs exactly once in 2n.

Choose one ordinary child of each ordinary component having any, giving disjoint decreasing paths terminating at t = 2^u 53^v−1. A terminal in C carries charge v. Outside C its path has capacity v+d, with

    d = max(0, floor(log₅₃((M−2)/(2(t−1))))).

Indeed, if a parent of x is y = c·53^w·x−1 with even c, then y−1 ≥ c·53^w(x−1). Multiplying over the chain yields the bound, including a path with zero ancestors. Core paths can be bounded more precisely. All the actual charges inside C sum to ∑v₅₃(q+1). Any outside continuation of a core path can begin only at an unspent core prime, and the possible additional charge there is at most d(q). Distinct continuations count disjoint ordinary vertices in the chosen path decomposition. Replacing the rough core-terminal capacities by this sum remains an upper bound even when two eligible continuations cannot coexist.

## Removing unreachable paths and unattainable last units

Both seeds must be checked. A possible ordinary root x divides either 53^262144+1 or 2^a+1. The inequality for the binary valuation bounds a by 2125549. Near the upper endpoint the complete superset of even supplier multipliers comes from powers of 2, powers of 53 and available squarefree ordinary factors, generated inductively in increasing size. The primary calculation tests the binary multiplicative order against a common multiple. The independent replay checks all admissible exponents by bounded discrete logarithms and generates multipliers with a priority queue. Both searches use compositeness only to reject candidates. The [reachability proof](SUPPLIER-REACHABILITY.md) gives the underlying supplier argument. At B = 2054 the search eliminates 14 terminals in each profile. Their total capacity is 2583.

For a remaining noncore terminal t > 100000 and d > 0, suppose its ancestors actually supply d units. Write each parent multiplier as c·53^w, with c even. The product of all the c is at most floor((M−2)/((t−1)53^d)), an integer between 2 and 105. Outside C the abundance cutoff excludes all odd simple factors below 106. Of the common primes below 106, the binary component consumes 5, while the components 5+1 and 13+1 consume 3 and 7. Hence the odd part of each c is 1 or 13. Simplicity permits 13 at most once in any individual multiplier. The search even permits its reuse in later multipliers and accepts early termination of the path as soon as the desired charge is achieved. Both choices enlarge the feasible set.

The depth-first OpenSSL calculation and breadth-first GMP replay independently reject the listed 868 allocations. The table credits at most one unit for each distinct terminal, omits all core vertices from this subtraction, and omits every terminal already removed by the seed-reachability test. The verifier also checks which listed terminals survive each abundance cutoff. Bounds in the last column are all below the required 262144.

| Extra core primes | Initial capacity | Core adjustment | Unreachable charge | Last units removed | Final upper bound |
|---|---:|---:|---:|---:|---:|
| 3301, 8191, 16381, 26407 | 264572 | −361 | 2583 | 868 | 260760 |
| 3391, 6781, 13567, 53887 | 264930 | −2 | 2583 | 868 | 261477 |
| 3391, 8191, 13567, 16381 | 265286 | −2 | 2583 | 868 | 261833 |
| 3391, 8191, 13567, 27127 | 265286 | −2 | 2583 | 868 | 261833 |

## Reproducing the finite certificate

The independently verified 2048-bit list has 1283 coordinates. Checking the thin band adds one new survivor after 323 OpenSSL modular tests. The GMP breadth-first replay visits 1761 states and makes 272719 necessary prime tests. The ordered input coordinates, certificate, replay outputs and verification code accompany this note. The numerical bound combines the previously checked Lean statements with the supplier argument and finite computation above. The uniform upper bound on a in the official frontier remains open.

```sh
python3 replay_terminal_band.py terminal-2048-pairs.txt terminal-4096-pairs.txt 2054
python3 profile_supplier_reach.py terminal-4096-pairs.txt 2054 41 > generated-profiles.jsonl
python3 prime_profile_charges.py terminal-4096-pairs.txt 2054 candidates.tsv
python3 last_charge.py candidates.tsv 2054 > all-losses.tsv
g++ -O3 replay_last_charge.cpp -lgmpxx -lgmp -o replay-last-charge
./replay-last-charge 2054 top-losses-2054.tsv
python3 verify_profile_charge.py terminal-4096-pairs.txt generated-profiles.jsonl top-losses-2054.tsv
```

Every triple in top-losses-2054.tsv occurs in all-losses.tsv. For the lower bound it suffices to check this selected, deduplicated list directly using the independent GMP program and then run the profile verifier.
