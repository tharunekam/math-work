# Transposed fifth-column search

Starting from the 20 four-of-six hits in the [71-table search](split-result.json), we obtained 26 distinct five-column configurations outside the 426 five-column subsets of the original Urpala–Egense tables. Each new configuration has four known full rows. No additional row met all five columns in the signed-factor search. The 26 configurations are new relative to that starting collection; the published literature also contains 24/25 near misses.

## Construction and equivalence

In a source grid let $C_1,\ldots,C_4$ be the four columns met by an extra row. Retain that row together with the four full rows, giving five rational row labels $R_i$. For any retained column $h$, write the five rational roots of $R_i+h$ over a common positive denominator $L$. If $g$ is the gcd of their nonnegative integer numerators, the transposed column labels are $(L/g)^2(R_i+h)$. They are five distinct integer squares with primitive compact roots. The four new known row values are $(L/g)^2(C_j-h)$. This normalization allows negative rows and zero square roots. Of the four possible anchors the driver chooses the one minimizing the largest primitive root, breaking ties lexicographically.

The registry compares all five labels. Two strictly increasing tuples define the same search shape if $C'_i=\alpha C_i+\beta$ for one positive rational square $\alpha$ and one rational $\beta$. Known row values transform as $y'=\alpha y-\beta$. All known rows are pooled when shapes agree, including any incoming copy of an original shape. Five distinct full rows would immediately produce a witness, with 25 independently checked natural-number square sums. The recorded denominator restriction applies in the displayed compact-root gauge of each grid.

## Search and controls

For every pair of columns, the search uses two different choices among the remaining three as bases. The pair and at least one of its chosen bases are present whenever a row meets four columns including the pair. The signed quotient enumeration from [the original calculation](split-denominators.md) therefore finds every four- or five-column row with a pair of root numerators equal up to one common modular sign.

For five square entries this is guaranteed if the reduced root denominator $q$ has $\omega(Q)\le3$, where $Q=q$ for odd $q$ and $Q=q/2$ for even $q$. For four square entries it is guaranteed if $\omega(Q)\le2$. Other rows may also be detected. There is no numerator cutoff and the prime exponents are unrestricted. The native and direct methods agreed on the complete sets of qualifying triple points for every tested denominator from 1 through 40.

Each four-of-five hit generates another transposition. The traversal ended after four generations because every resulting shape was already in the registry.

| Generation | Fresh shapes | Signed triples | Divisor ratios | Direct control points | Four-of-five hits | Further fresh shapes |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 20 | 400 | 26,495,264 | 3,555 | 43 | 4 |
| 2 | 4 | 80 | 13,832,544 | 777 | 5 | 1 |
| 3 | 1 | 20 | 14,117,056 | 210 | 2 | 1 |
| 4 | 1 | 20 | 9,088,056 | 177 | 1 | 0 |
| **Total** | **26** | **520** | **63,532,920** | **4,719** | **51** | **6** |

All 104 known grid–row pairs were recovered. Another 4,280 pairs met three columns. The receipt lists the 51 four-of-five hits, their transpositions, the canonical root tuples, the rational known rows, and signed native-stream digests for each generation. The independent normalization audit checked all 452 equivalence classes, the 20 known square entries in each, and all 71 transposition links including the first 20. Its comparison uses ratios to the full span and directly transports the four rows and five labels at each link.

The first remaining denominator class for an individual five-column grid has $\omega(Q)=4$. The pair-product constraint on four of five projective sign classes also applies to these 26 grids. Other starting five-label shapes or four-entry rows having distinct sign classes can generate different configurations.

## Replay

Run the commands from this directory with a C++17 compiler and Python 3.10 or newer.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror split_pairs.cpp -o split_pairs
python3 transpose_search.py --engine ./split_pairs --output replay-transpose.json
cmp replay-transpose.json transpose-final.json
python3 check_transposes.py --receipt replay-transpose.json
```

The SHA-256 of the recorded [receipt](transpose-final.json) is `2e2af3650f0742b5efb1a100b5844dc837499ce013bd7c8866a1a27a16fba038`.
