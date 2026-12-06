# All prescribed totals for 178 further targets

For every target m in the eleven intervals below and each integer c>m, there is an exact c-edge-coloring of the countably infinite complete graph with no infinite induced complete subgraph using exactly m colors.

| Selected anchor order | Upper bound on full cells | Target interval | Same-residue pairs checked individually |
| --- | --- | --- | --- |
| 52 | 39 | 1229–1248 | 19,794 |
| 54 | 41 | 1330–1349 | 19,532 |
| 56 | 44 | 1435–1452 | 17,364 |
| 58 | 46 | 1544–1561 | 17,130 |
| 60 | 48 | 1657–1674 | 16,896 |
| 62 | 51 | 1774–1789 | 14,830 |
| 64 | 53 | 1895–1910 | 14,568 |
| 66 | 56 | 2020–2033 | 12,572 |
| 68 | 58 | 2149–2162 | 12,376 |
| 70 | 61 | 2282–2293 | 10,454 |
| 72 | 63 | 2419–2430 | 10,286 |

Use the direction-matching construction in [MATCHING36-50.md](MATCHING36-50.md). At order s, with t complete label pairs, there are at most s−2t layer endpoints. Every pair of labels collides in at most one layer. The dynamic program in [matching34.mjs](matching34.mjs) bounds the number E of full cells using both restrictions. For each order we recompute this bound at every t. The argument allows deleted cells, unused vertices, F9 and disjoint components. For each target select h=1 or 2 so that m−h has the parity of T(s). Direct arithmetic gives T(s−2)<m−h<T(s)−2Emax. These strict inequalities, the opposite parity at s−1, and palette monotonicity at larger orders exclude the internal value on every subset. Padding and the infinite tail give total shift h as described in [the twelve-target proof](COLLISION40-50.md).

The cofinite affine capacity gives all larger internal totals outside its finite missing set. For each m, the [different-residue theorem](../../modulo-three/README.md) supplies the exceptional pairs with c and m unequal modulo three. This accounts for 332,014 of 497,816 exceptional pairs. We generated and literally checked the 165,802 same-residue pairs. These use 163,378 two-class and 2,424 three-class witnesses. Grouping identical finite graphs across different targets gives 121,453 distinct graph checks within the order groups, covering 2,807,174,838 finite edges, 23,098,352 attachments and 592,607,753 class-prefix palettes.

The exact exported verification function ran in V8. The [report](matching52-72-report.json) records bounds, per-target obligations and witness digests. From this directory run the following command to check the complete packet.

```sh
node verify-ranges.mjs matching52-72-certificates.json matching52-72-report.json
```

For the paired-edge and homogeneous constructions, the canonical transfer and the earlier congruence results, see the credits in [COLLISION40-50.md](COLLISION40-50.md).
