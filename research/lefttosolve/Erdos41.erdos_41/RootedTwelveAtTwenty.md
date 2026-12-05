# Exact rank-20 extensions of the three smallest rank-12 rows

Fix one of the three rank-12 seeds in `rank12-low-price-spectrum.json`. For an increasing nonnegative integer B₃ row, measure its price by the maximum of aᵢ/i³ over one-based ranks. The exact minimum prices among all 20-term extensions of the three seeds are listed below.

| Rank-12 seed, first four entries | Rank-20 minimum | Critical rank | Complete rank-20 rows at search cap | All visited nodes |
|---|---:|---:|---:|---:|
| 0, 4, 7, 27 | 1007/972 | 18 | 1 | 124666 |
| 0, 2, 5, 21 | 4187/4000 | 20 | 2 | 197033 |
| 0, 3, 8, 27 | 4345/4096 | 16 | 99 | 361038 |

Each minimizing row is unique for its prescribed seed. All three minima exceed one, so none of these three promising rank-12 prefixes can survive the twentieth unit cubic deadline. The first row gives the unrestricted upper bound 1007/972. Its largest ratio occurs at rank 18, where 6042/18³ = 1007/972. The corresponding rank-19 minimum for its seed was 2003/2048. These numbers concern finite rows.

The JSON records all exact witnesses, branch caps and frontier counts. `node verify_rooted_twelve_through_nineteen.mjs --twenty` repeats the independent ordinary-sumset and signed-table exhaustive searches. The ordinary search extracts least bits, the signed search greatest bits. Both agree on every depth count, minimizer and multiplicity. Direct enumeration also found all 1540 repeated-allowed unordered triple sums distinct in each twenty-term witness. `RootedTwelveAtTwenty.lean` supplies positive-witness proof source for the pinned checker. The exhaustive lower bounds are native enumeration results. This checkpoint has no kernel receipt for the new Lean module.
