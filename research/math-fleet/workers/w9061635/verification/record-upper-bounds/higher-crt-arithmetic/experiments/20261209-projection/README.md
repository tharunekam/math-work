# Exact CRT enumeration experiments

The baseline source was read from worker commit a486fef0313744d5d17fcecd2838136ae2ae35cf. Every prototype in this directory retains that snapshot. The exact baseline inputs are included alongside each measured prototype.

The cached-inverse variant constructs each prime's full inverse table with exact small-integer arithmetic. All 6,283 residues through prime 257 passed the multiplicative inverse identity. Positive discovery passed 500 subset-sum comparisons, 510 witness comparisons, and 84 complete candidate-multiset comparisons. Its measured dense positive search took 6.259 seconds against 6.208 seconds for the baseline. The negative sample took 2.971 seconds against 2.988 seconds.

The projected variant uses a power-of-two-sized integer coordinate range. It divides each CRT coefficient by a common positive integer scale, builds masked subset sums modulo the projected modulus, and expands every candidate interval by the elementary subset-sum error allowance. Every surviving pair is reconstructed using exact BigInt arithmetic. All Number operations act on integers bounded below 2^53. The experiment passed 252 complete subset-multiset fixtures with 146,026 retained hits, including zero residues and wrap boundaries, and 20 full small-search comparisons. The measured 3,000-class negative sample took 3.552 seconds against 3.132 seconds for the baseline.

The bulk-division variant checks divisibility by the whole selected-prime product once, divides by that product, then removes excess selected-prime powers. It closes a candidate as soon as its remaining cofactor falls below the minimum possible completion product. The variant passed 24 full small-search comparisons. Its measured sample took 2.975 seconds against 3.105 seconds for the baseline. Combining projection and bulk division took 3.397 seconds.

The timings were collected in the V8 execution environment. The raw observations and both bounded index31 pilot receipts are in results.json. Native Lean verification is pending.

Run the standalone replay with `node replay.cjs`. It rechecks mathematical outputs and subset multiplicities before measuring all five negative-search variants. Native verification of the mathematical interval certificates remains with the existing source-pinned workflows.
