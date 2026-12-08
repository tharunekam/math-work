# The 26407 ordinary-support branches

The X arm contains the ten fixed primes in `Repeated41TailEulerOvershoot.fixed` and the four primes 26407, 131071, 166783 and 524287. The Y arm contains the same ten fixed primes and the seven primes 26407, 131071, 262111, 524287, 524221, 671743 and 4194271.

A mask records which additional named primes belong to the actual ordinary support. The first prime carries bit zero. The X names in order are 671743, 1048447, 1048573, 2096893 and 4194271. The Y names in order are 10747903, 13520383, 13676287, 13770751, 16777183 and 33554167. X and Y have independent mask numbering.

| Arm | Masks | Direct Euler exclusion | Direct supplier exclusion | Further strict deficits | Candidate masks |
| --- | ---: | ---: | ---: | ---: | --- |
| X | 32 | 14 | 8 | 6 | 1, 10, 17, 26 |
| Y | 64 | 8 | 0 | 51 | 29, 30, 39, 43, 45 |

## The two mathematical statements

The direct theorem assumes that the listed base lies in the ordinary support, that ordinary successors other than 2 and 41 lie in that support, and that the support satisfies its exact Euler-product identity with positive exceptional factors. It constructs the mask from actual membership. On X, no two of 671743, 1048447 and 1048573 can coexist, and 2096893 forces 1048447. On Y, at most four of the six primes can occur, and the four smallest cannot all occur together.

For the other 66 rows, the integer calculation of the strict deficit uses exceptional prime powers at least `2^64` and a reciprocal-mass scale of `10^18`. Fifty-seven rows have a strict deficit. To rule these rows out for an actual support, the upper bound on the mass of the remaining primes must hold. The supply-chain partition and the row-specific upper bounds on its anchor-free and individual anchored chains are the remaining physical estimates. The nine candidate masks merely survive these tests.

## Finite packing certificate

The underlying computation is in `research/erdos1052/prime41-tail/support-continuations-2119/packing26407.py` and its companion JSON. The script `reproduce_packing.py` reruns the published search, verifies every original result, and extracts its weight tables. For each row, `compact_duals.py` gives one nonnegative integer price to each distinct unused ordinary anchor. Every nonempty submask weighs at most the sum of its anchor prices. Pairwise disjoint choices therefore charge each price at most once. The separate cost of the empty submask plus the sum of all prices equals the original optimum in all 66 rows.

The one row needing a price above its singleton weight is Y mask 29. Its two-anchor mask 3 exceeds the two singleton weights by 2,375,312,599 units. Allocating that amount to the first anchor pays for the two-anchor choice. All 511 nonempty subsets of that row obey the resulting inequality.

The package stores the 66 rows, their ordered anchor primes, prices, weight arrays, and upper bounds in `anchor-prices.json.gz`. Across the two arms there are 15,550 nonempty submask inequalities.

## Reproduction

From the root of the swarm checkout, the following commands regenerate the numerical certificates. The two packing computations use Python integer and rational arithmetic.

```bash
orig=research/erdos1052/prime41-tail/support-continuations-2119
cert=verification/erdos1052/support-26407-packing
out=$(mktemp -d)
python3 "$cert/reproduce_packing.py" "$orig/packing26407.py" "$orig/packing26407.json" "$out/rows"
python3 "$cert/compact_duals.py" "$out/rows" "$out/anchor-prices.json.gz"
cmp "$cert/anchor-prices.json.gz" "$out/anchor-prices.json.gz"
```

The Lean sources and individual compiler and kernel replay receipts are on this branch. The root Erdős 1052 statement and the physical estimates described above remain open.
