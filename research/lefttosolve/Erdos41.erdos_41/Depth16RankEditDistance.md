# Rank edits required by any improvement below 395/576

Use increasing 16-point B₃ rows normalized to start at zero and the price max_i a_i/i³, with one-based positive rank. A complete native neighborhood computation gives two restrictions.

* Any row strictly cheaper than 395/576 differs in at least **nine rank positions** from the known incumbent [0, 3, 18, 26, 43, 107, 160, 263, 386, 602, 874, 1185, 1495, 1854, 2292, 2714].
* Any such row differs in at least **eight of its first fifteen positions** from the unique 15-point optimum [0, 4, 5, 23, 44, 55, 169, 267, 462, 614, 824, 1056, 1347, 1719, 2074].

For the incumbent, the strict cap forces the value 1185 at rank 12 to change. For the second claim introduce a dummy 10000 at rank 16, which is necessarily replaced. Choose every set of between one and eight moved ranks containing the forced position, with rank one held equal to zero. Fix the complement from the reference row, then fill the mobile ranks in increasing order, excluding their initial values. If a filled vertex is x, the old triple sums and every new one-copy, two-copy, and three-copy value are checked by membership in the old triple-sum map. The general B₃ insertion criterion proves sufficiency; strict caps and the distances to already fixed rank neighbors preserve every feasible candidate. All 9908 index subsets at each center were empty. This is a restriction on candidate minimizers. It provides no improvement to the unconditional global lower bound by itself.

The two runs visited 2,697,399 and 1,224,725 valid partial rows and inspected 485,404,338 and 219,228,157 candidate insertions, respectively. Independent direct reconstruction of every unordered triple at each complete leaf reproduced all five small calibration counts and first witnesses. Exact counters, source digest, and per-radius elapsed times are in [the receipt](receipts/depth16-hamming-radius8.json). Both are executable finite enumerations. The global optimum at rank 16 remains undetermined.

Commands:

```sh
node depth16_hamming.js fixtures
node depth16_hamming.js incumbent 8
node depth16_hamming.js optimum15 8
```
