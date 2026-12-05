# The interval-90 upper bound

For the registered step, every four-term-progression-free subset of the integers from 1 through 90 must have cardinality at most 40. The ordinary Erdős 142 root already has a credited proof. This step belongs to the separately listed lower-bound variant. It is worth five catalogue points.

## Sharpness

Fausto Cariboni lists the following 40-element example in the OEIS data for A003003. The table attributes the exact values at lengths 53–112 to Zehui Shao, Fei Deng, Meilian Liang and Xiaodong Xu, published in 2012. [Original paper](https://doi.org/10.1016/j.jcss.2011.09.003)

```text
1 2 3 5 6 8 9 10 15 16 17 19 30 34 35 37 38 39 43 45
46 48 50 63 64 66 67 68 72 74 75 77 78 79 83 85 86 88 89 90
```

The Lean witness proves distinctness, interval membership, the cardinality and the absence of a four-term progression for every positive common difference. A separate arithmetic check visits all 1,305 progressions in this interval. The Lean axiom audit reports `propext` and `Quot.sound`. [Cariboni’s witness](https://oeis.org/A003003/a003003_1.txt)

## The upper-bound computation

Let r(m) be the largest size of a four-term-progression-free set in an interval of length m. Deleting the last position gives r(m) ≤ r(m−1)+1. When the proposed value stays constant, a counterexample of size r(m−1)+1 would have to contain both endpoints. Any j consecutive selected points span an interval long enough to contain a progression-free j-element set. Bounds established at shorter lengths therefore give lower bounds for every gap between selected positions.

The C++ search fixes a tuple of right endpoints and enumerates the remaining positions subject to those necessary span bounds. It rules out choices completing a progression. The partitioned implementation assigns each right-endpoint tuple to one shard. Every shard records the proposed bound, number of tested tuples, visited nodes and surviving candidates at every length. The merger checks coverage at all lengths and rejects missing rows, duplicate partitions and surviving candidates. The published table supplies the proposed bounds for this induction. Each plateau requires an exhaustive check. [Published values](https://oeis.org/A003003/b003003.txt)

`FourTermBlock24.lean` and `FourTermBlock30.lean` express smaller bounds as statements about arbitrary membership masks. `IntervalBridge.lean` connects canonical progression-free sets to the ordered-position constraints. Their verification results are tracked separately from the universal length-90 theorem.

The independently checked theorem `FourTermInterval.upper_of_search` in `IntervalSearch.lean` converts a failed exhaustive search into a rigorous upper bound for all selections on a specified interval. The first checked instance gives an upper bound of eight on an interval of length 12. [Lean receipt](verification/interval-search-receipt.json)

The complete catalogue file still requires a Lean proof of the upper bound. A passing exhaustive C++ run supplies computational evidence. The final submission requires a kernel-checked certificate or a formally verified exhaustive computation, expressed in the canonical Finset statement, followed by the upstream checker. [Exact reduction](https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.lean)
