# Sharpness of the finite short-gap bounds

The error constants 12 and 5 in SHORT-GAPS.md are attained on full-line Rule 30 orbits started from finite black sets, with zero charged pairs in each observation window. The three explicit seeds are in `gap-sharp-seeds.json`. They give the following counts at sites 0 and 2, on the first n rows.

| n | B | A | Charged gap statistic | Value | Equality |
| --- | --- | --- | --- | --- | --- |
| 35 | 2 | 16 | E17 | 0 | A−2B = 12 |
| 19 | 3 | 1 | E8 | 0 | 2B−A = 5 |
| 17 | 3 | 1 | E7 | 0 | 2B−A = 5 |

For example the two black observations of the 35-row center trace are at 5 and 23. Each window has the starting convention in SHORT-GAPS.md. Thus any finite coefficient multiplying the same short-gap count requires an additive error at least the displayed value. The first direct replay evolved a packed integer representing the complete finite initial configuration. The companion Python script uses sets of signed positions and the three-cell local Boolean rule. This sharpness concerns universal estimates over finite-support starts. The distinguished singleton is a separate orbit.
