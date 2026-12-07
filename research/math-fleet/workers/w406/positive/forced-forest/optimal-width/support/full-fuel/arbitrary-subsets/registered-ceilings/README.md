# Least prime ceilings for three registered prime-127 children

The starting states are TheBarLab’s finite-43 recurrence reached through W43/W36’s original search and W114’s certificate data. From the prime-127 state, the three branches considered here end their five-edge prefix at 191, 257 and 281. Each has 41 remaining levels and zero remaining factors of three.

| Starting prime | Least possible largest inserted prime in 41 steps | Reachable prime labels through the boundary | Candidate products checked |
| ---: | ---: | ---: | ---: |
| 191 | 6,511,422,029,821 | 14,145 | 266,590 |
| 257 | 8,795,010,891,703 | 9,623 | 182,648 |
| 281 | 35,184,094,183,423 | 11,349 | 220,859 |

At each boundary a concrete 41-step history keeps the original scale strictly below twice the weight at every prefix. At the immediately smaller integer, every arithmetic history has length at most 40 even if one drops the strict inequality. These conclusions concern the original arithmetic transition and its terminal test. The registered witness recurrence also takes a price row and cutoff at every nonterminal state.

For a zero-three state, a new prime has the unique form `p+1 = 2^k ∏U`, with `U` a subset of the current ordinary prime support. Every predecessor lies below the newly inserted prime. A finite history is recovered by taking a forest of predecessor trees with pairwise disjoint origins and sorting its inserted primes. An origin is an initial token or a newly available Mersenne prime. Each is consumed at most once. Unused initial and free origins need no final tree.

For each number of inserted primes and set of consumed origins, the search retains the least exact product of `(p+1)/p`. This is the growth of the terminal ratio. Disjoint trees multiply these products. The primary search partitions by the least unused origin, and the independent check processes one tree class at a time by forward subset knapsack. Both agree by integer cross-multiplication at every reachable length on both sides of each boundary.

The separate closure check proves primality of every proposed label by trial division through its square root. It enumerates every compatible ordinary subset and every possible dyadic multiplier. Each omitted candidate has a checked proper divisor or fails Fermat’s congruence. The generator independently uses recursive Lucas certificates. No probabilistic primality assumption enters the final check.

Run `node solve.cjs` to reconstruct and validate the three boundary pairs. Its output is `sharp-bounds.json`. Running `node solve.cjs --discover 100000000000000` separately finds the boundaries by binary search over the sorted eligible prime labels. Run `node export-histories.cjs` for the 525 distinct full-history edges and 237 recursive Lucas certificates, and `node render-histories.cjs` for the resulting Lean declarations. The numerical replay checks each removed subset, scale, resource counter, and terminal inequality. The new Lean declarations await their pinned-toolchain check.

Enumerating all extremizers gives 24, 36 and 6 arithmetic histories for 191, 257 and 281 at their respective sharp ceilings. Of these, 4, 24 and 4 stay strictly below the terminal threshold. Their full sorted suffixes are preserved in `extremizers.json` and reproduced with `node count-optimal.cjs`. The original prime-383 arm independently has nine strict histories at its smaller bound of 4,115,825,761.
