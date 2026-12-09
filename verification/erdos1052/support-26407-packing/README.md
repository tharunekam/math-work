# The 26407 ordinary-support branches

The X arm contains the ten fixed primes in `Repeated41TailEulerOvershoot.fixed` and the four primes 26407, 131071, 166783 and 524287. The Y arm contains the same ten fixed primes and the seven primes 26407, 131071, 262111, 524287, 524221, 671743 and 4194271.

A mask records which additional named primes belong to the actual ordinary support. The first prime carries bit zero. The X names in order are 671743, 1048447, 1048573, 2096893 and 4194271. The Y names in order are 10747903, 13520383, 13676287, 13770751, 16777183 and 33554167. X and Y have independent mask numbering.

| Arm | Masks | Direct Euler exclusion | Direct supplier exclusion | Further strict deficits | Candidate masks |
| --- | ---: | ---: | ---: | ---: | --- |
| X | 32 | 14 | 8 | 6 | 1, 10, 17, 26 |
| Y | 64 | 8 | 0 | 51 | 29, 30, 39, 43, 45 |

## The two mathematical statements

The direct theorem assumes that the listed base lies in the ordinary support, that each prime divisor of a supported prime's successor lies in that support unless the divisor is 2 or 41, and that the support satisfies its exact Euler-product identity with positive exceptional factors. It constructs the mask from actual membership. On X, no two of 671743, 1048447 and 1048573 can coexist, and 2096893 forces 1048447. On Y, at most four of the six primes can occur, and the four smallest cannot all occur together.

For the other 66 rows, the integer calculation of the strict deficit uses exceptional prime powers at least `2^64` and a reciprocal-mass scale of `10^18`. Fifty-seven rows have a strict deficit. To rule these rows out for an actual support, the upper bound on the mass of the remaining primes must hold. The forest theorems construct the supply-chain partition from distinct odd vertices and unique suppliers. The row-specific analytic obligations are the total cost of the anchor-free chains and the cost of each chain carrying an anchor. The formal recursion covers transitions inside the search rectangle and supplies bounds beyond it. Connecting its finite root sieve and valuation tests to every actual chain remains open. The nine candidate masks merely survive these tests.

## Finite packing certificate

The underlying computation is in `research/erdos1052/prime41-tail/support-continuations-2119/packing26407.py` and its companion JSON. The script `reproduce_packing.py` reruns the published search, verifies every original result, and extracts its weight tables. For each row, `compact_duals.py` gives one nonnegative integer price to each distinct unused ordinary anchor. Every nonempty submask weighs at most the sum of its anchor prices. Pairwise disjoint choices therefore charge each price at most once. The separate cost of the empty submask plus the sum of all prices equals the original optimum in all 66 rows. The Lean witnesses in `Support26407PackingOptimality` exhibit a choice of pairwise disjoint masks attaining each of the 66 upper bounds.

The one row needing a price above its singleton weight is Y mask 29. Its two-anchor mask 3 exceeds the two singleton weights by 2,375,312,599 units. Allocating that amount to the first anchor pays for the two-anchor choice. All 511 nonempty subsets of that row obey the resulting inequality.

The package stores the 66 rows, their ordered anchor primes, prices, weight arrays, and upper bounds in `anchor-prices.json.gz`. Across the two arms there are 15,550 nonempty submask inequalities.

## Anchor-free leaves outside the finite search

A supplier chain rooted at an odd prime $q>2$ has exact common-denominator charge at most $4\cdot 10^{18}D/(q+1)$. Here $D$ is the product of $p-1$ over all outside vertices. For a represented free leaf, $q+1=2^a41^b$. Distinct physical leaf heads give distinct exponent pairs, so the cost of a finite collection can be bounded by summing over a rectangular grid. Every chain beyond both exponent cutoffs is counted in only one strip.

| Exterior strip | Unrounded numerator | Unrounded denominator | Ceiling in units of $D$ |
| --- | ---: | ---: | ---: |
| $a>52$ | $4\cdot10^{18}\cdot41$ | $40\cdot2^{52}$ | 911 |
| $a\le52,\ b\ge10$ | $4\cdot10^{18}$ | $40\cdot41^9$ | 306 |

The exterior total is at most $1217D$. The finite rectangle $1\le a\le52,\ 0\le b<10$ retains its actual mass. To finish the physical packing bound, derive the represented leaf and multiplier forms from support factorization and valuations, then bind the finitely many surviving roots and their transitions to the numerical weights in the 66 rows.

## Reproduction

From the root of the swarm checkout, the following commands regenerate the numerical certificates. The two packing computations use Python integer and rational arithmetic.

```bash
orig=research/erdos1052/prime41-tail/support-continuations-2119
cert=verification/erdos1052/support-26407-packing
out=$(mktemp -d)
python3 "$cert/reproduce_packing.py" "$orig/packing26407.py" "$orig/packing26407.json" "$out/rows"
python3 "$cert/compact_duals.py" "$out/rows" "$out/anchor-prices.json.gz"
cmp <(gzip -dc "$cert/anchor-prices.json.gz") <(gzip -dc "$out/anchor-prices.json.gz")
```

The Lean sources and individual compiler and kernel replay receipts are on this branch. The root Erdős 1052 statement and the physical estimates described above remain open.

The final archive and its manifest are in `session-6f07/`. Using the upstream Lean 4.33.1 release (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) on PATH, the following command rebuilds all sources in dependency order and replays every object with the independent Lean kernel checker. The script writes each command's output and exit status.

```bash
python3 "$cert/session-6f07/replay_snapshot.py" "$cert/session-6f07/final-sources.tar.gz" "$out/lean"
```
