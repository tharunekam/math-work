# Minimum exponent 14 after 6,069 exclusions

Both residual pairs have since closed in the [full minimum-14 proof](WeightedSeparation14.md). The checkpoint below records the preceding 6,069 exclusions.

Among the 6,071 possible pairs of odd cardinalities in the minimum-exponent-14 grid, 6,069 are now excluded for arbitrary support heights and gaps. Within the range `c ≤ 13,333,335` and `3 ≤ n ≤ 13,333,333`, the remaining ordered pairs `(ordinary c, exceptional n)` are

| Ordinary cardinality | Exceptional cardinality |
| ---: | ---: |
| 144,927 | 9,004,479 |
| 1,759,365 | 3,864,027 |

The [first two checks](WeightedSeparation14Shallow.md) settled 5,970 pairs. The [new exact record](weighted-separation-14-layers.json) and [replay](verify_weighted_14_layers.cjs) settle another 99. Ninety close in the next shared-prefix search and nine close after extending the height budget. Both precision profiles close the same 99 rows and agree on every last occupied exponent. The largest among these 99 is 78,679. The finite-window argument covers exponents beyond each search budget because an empty prefix frontier has no extension.

For the second unresolved pair the search recorded here reaches height 24,000, where 673 prefixes remain. It examined 59,558,211 prefixes. That surviving set supplies a starting point for further arithmetic tests. The result for minimum exponent at least 15 remains complete throughout the full cardinality range.

```sh
node verify_weighted_14_shallow.cjs --second-precision
node verify_weighted_14_layers.cjs --second-precision
```
