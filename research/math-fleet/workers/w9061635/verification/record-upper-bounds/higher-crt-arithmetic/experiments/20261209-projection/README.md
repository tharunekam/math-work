# Exact CRT enumeration experiments

The baseline source was read from worker commit a486fef0313744d5d17fcecd2838136ae2ae35cf. Every prototype in this directory retains that snapshot. The main enumeration sources continue to use the baseline algorithm.

The cached-inverse variant constructs each prime's full inverse table with exact small-integer arithmetic. All 6,283 residues through prime257 passed the multiplicative inverse identity. Positive discovery passed 500 subset-sum comparisons, 510 witness comparisons, and 84 complete candidate-multiset comparisons. Its measured dense positive search took6.259seconds against6.208seconds for the baseline. The negative sample took2.971seconds against2.988seconds.

The projected variant uses a power-of-two-sized integer coordinate range. It divides each CRT coefficient by a common positive integer scale, builds masked subset sums modulo the projected modulus, and expands every candidate interval by the proved elementary error allowance in the source comments. Every surviving pair is reconstructed using exact BigInt arithmetic. All Number operations act on integers bounded below2^53. The experiment passed252 complete subset-multiset fixtures with146,026 retained hits, including zero residues and wrap boundaries, and20 full small-search comparisons. The measured3,000-class negative sample took3.552seconds against3.132seconds for the baseline.

The bulk-division variant checks divisibility by the whole selected-prime product once, divides by that product, then removes excess selected-prime powers. It closes a candidate as soon as its remaining cofactor falls below the minimum possible completion product. The variant passed24 full small-search comparisons. Its measured sample took2.975seconds against3.105seconds for the baseline. Combining projection and bulk division took3.397seconds.

The timings were collected in the V8 execution environment. The raw observations and both bounded index31 pilot receipts are in results.json. These experiments have no native Lean verdict.

Run the standalone replay with `node replay.cjs`. It rechecks mathematical outputs and subset multiplicities before measuring all five negative-search variants. Native verification of the mathematical interval certificates remains with the existing source-pinned workflows.
