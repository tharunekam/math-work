# Recovering the first twelve positive-index minima

The upstream definition `OMA.S_oeis_a187142.a n` takes the infimum over positive natural radicands whose complete continued fraction has exactly `n` distinct terms. A witness at radicand `w` and a check of each positive radicand below `w` determine that infimum, even though the defining set extends to infinity.

`A187142Minimum.count` reads one base-16 digit per radicand from an independently generated table. Index zero is unused. I generated the remaining 919 entries by following the integer continued-fraction recurrence for each square root until the first repeated state, inserting the integer part and every partial quotient into a set. Thirty radicands were perfect squares. The 889 other radicands used 9,294 periodic states altogether. The longest period was 60 at radicand 919. The counts for radicands 1 through 919 sum to 4,526.

| Number of distinct terms | First radicand | Prime decomposition for H1 |
| --- | --- | --- |
| 2 | 2 | 2 |
| 3 | 7 | 7 |
| 4 | 14 | 2 · 7 |
| 5 | 19 | 19 |
| 6 | 61 | 61 |
| 7 | 94 | 2 · 47 |
| 8 | 151 | 151 |
| 9 | 211 | 211 |
| 10 | 436 | 4 · 109 |
| 11 | 604 | 4 · 151 |
| 12 | 844 | 4 · 211 |
| 13 | 919 | 919 |

The finite verification in `A187142Minimum.lower_bounds` checks `firstWithCount (count k) ≤ k` for every `k < 920`, in 115 blocks of eight. `table_spec` checks the witness and primality conditions for the twelve indices. `finish` uses `IsLeast.csInf_eq` to pass to the upstream infimum. Its sole premise equates the actual distinct-term cardinality and `count k` for `1 ≤ k ≤ 919`. The aggregate proof discharges that premise with the continued-fraction bridge, the orbit certificates, and `A187142Comparison.counts_agree`.

The integer data agree with Chai Wah Wu’s published sequence table. The result concerns the finite reduction H1. [OEIS A187142](https://oeis.org/A187142) · [Table through n = 528](https://oeis.org/A187142/b187142.txt)

## Lean verification

`MinimumCore.lean` substitutes an arbitrary natural-valued function for the distinct-term count and uses the same infimum and H1 conclusion. Lean checked every numeric block, the twelve prime witnesses, and the least-element argument. It exited 0 in 160.89 seconds, with 738,724 KiB peak memory. Its axiom report for `finish` listed `propext`, `Classical.choice`, and `Quot.sound`. The combined source still requires the upstream checker verdict on the actual `cfTerms` and `H1` imports.

| File | SHA-256 |
| --- | --- |
| Production minimum component | `ecc6526d137a06e1e5cb6f664ae6a53474a0160a9f3d6e303dc9a5226bed62c2` |
| Generic Lean verification source | `336037125be996ecc3b814e35f8dfd0c48cb5a887576ad41259825ee90b2afe9` |
| Generic Lean verification log | `c070fcdb722964d3ed49b899fc37e809ee2485b65d6241d6da471ecae054cf4f` |
