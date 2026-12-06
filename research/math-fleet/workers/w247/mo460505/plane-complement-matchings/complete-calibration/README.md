# Ten complete 133-point tables tested against the intrinsic pencil condition

The two seven-orbit examples and eight cyclic examples are complete Steiner triple systems on the requested 133 points. The universal line word is required to move exactly the three points of any ordered line in a genuine (133,3,13) geometry. Here the comparison uses the original stock-verified word in [the line proof](../README.md).

Across the ten full tables, no ordering of any of the 29,260 physical lines gives the required supported permutation. Even the best of all 175,560 ordered tests moves 89 exterior points in addition to the three points of the line. Each of the 1,134 closed planes that do occur has a connected translation graph on its 120 exterior points, showing that connectivity by itself does not distinguish these calibrations.

| Complete table | Actual 13-point planes | Minimum exterior points moved by the line word | Single-Pasch trades |
|---|---:|---:|---:|
| four axes | 56 | 90 | 1253 |
| one axis | 14 | 95 | 966 |
| C133 0 0 | 133 | 94 | 2527 |
| C133 0 1 | 133 | 92 | 2128 |
| C133 0 2 | 133 | 98 | 2793 |
| C133 0 3 | 133 | 89 | 2128 |
| C133 1 0 | 133 | 98 | 3591 |
| C133 1 1 | 133 | 96 | 3059 |
| C133 1 2 | 133 | 93 | 3724 |
| C133 1 3 | 133 | 98 | 3458 |

The closed-plane census uses the three translations around each line. Every 13-point plane containing the line gives a connected ten-point exterior component. A ten-point component yields a plane exactly when its union with the line is closed under the entire physical multiplication. This reconstructs every plane directly and agrees with the earlier enumeration by three-point closures.

Across the ten inputs all 25,627 individual Pasch trades were tested, reduced to 493 orbits under verified translations. None creates a new 13-plane. Exactly 3,010 retain the original plane count. Any newly created 13-plane must contain a newly inserted line, for otherwise all its products would have been unchanged. Thus the four new lines suffice to check every potential gain. Checking the previously closed planes through a deleted line accounts for every possible loss.

The plane-preserving trades in the second cyclic family lead to the [independent 4^133 switches at 133 locations](../../point-transitive-cyclic-reduction/full-cyclic-systems/independent-pasch-switches/README.md), including complete examples with trivial automorphism group and exactly 133 proper 13-planes. [Verifier](verify.cjs) and [detailed receipt](receipt.json).
