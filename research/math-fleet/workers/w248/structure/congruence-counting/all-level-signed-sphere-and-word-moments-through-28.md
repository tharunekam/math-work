# The original signed sphere and its shortest-word moments through radius 28, at all levels n ≥ 1341

For an element x of the original signed SL₂(ℤ/n) sphere of radius r, write w(x) for its number of shortest literal words on S, S⁻¹, T, T⁻¹. This census determines the three integers g_r=Σ1, F_r=Σw and M_r=Σw² for **every** n≥1341 through radius 28. The ledger gives signed corrections to the integral values. A missing level or a missing radius has all three corrections zero.

| r | Integral population | Integral shortest strings | Integral sum of squares | Levels with a correction | Largest exceptional n |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 25 | 785,672 | 447,965,538 | 2,604,807,853,458 | 43 | 1658 |
| 26 | 1,271,244 | 958,292,974 | 8,058,374,179,474 | 403 | 2269 |
| 27 | 2,056,916 | 2,050,002,586 | 25,039,382,832,098 | 791 | 3098 |
| 28 | 3,328,160 | 4,385,398,246 | 77,532,477,439,874 | 1,756 | 4287 |

All three statistics agree with the infinite signed group through radius 28 at every n≥4288. The largest radius-28 population loss, 34,372 endpoints, occurs at 1440. The largest loss of geodesic strings, 16,248,704, occurs at 1348. A projective congruence class through radius 28 can have five distinct integral matrices up to sign; this occurs at exactly 1440 and 1549.

## The first decrease in the unnormalized sum of squares

At every n≥1341, the signed quotient's M_r is at least the integral value through r=27. At r=28 it is smaller at precisely three levels.

| n | Actual g₂₈ | Actual F₂₈ | Actual M₂₈ | Change in M₂₈ |
| ---: | ---: | ---: | ---: | ---: |
| 1403 | 3,322,464 | 4,382,831,590 | 77,532,072,689,538 | −404,750,336 |
| 1417 | 3,320,388 | 4,381,624,550 | 77,530,917,109,634 | −1,560,330,240 |
| 1451 | 3,321,632 | 4,383,050,982 | 77,532,464,062,338 | −13,377,536 |

These three quotient layers individually have strictly higher mean, mean square and variance of w per matrix than the corresponding integral layer. In fact all three normalized inequalities are strict at **every** exceptional level of each of radii 25–28. The squared coefficient of variation, M_r g_r / F_r² − 1, decreases at each of the 43, 403 and 791 exceptional levels at radii 25–27. At radius 28 it increases at 46 exceptional levels and decreases at the remaining 1,710. The verifier uses exact integer cross-products for these comparisons.

## Signed reduction and independent verification

Enumerate every integral projective point within radius 28 by outward branches of the trivalent hexagon tree. Match primitive bottom rows by the positive direction of their difference and divisors of that difference. For each matched oriented row pair test both entries of the top row. This visits 4,356,612 integral projective matrices, 1,028,458 primitive bottom rows of height at most 3,927, 348,035,303 row matches and 2,876,617,279 top-row comparisons. Exactly 1,968,342 distinct integral projective points belong to a repeated class somewhere in the specified level range.

Keep both signed lifts of each integral point, their exact signed word lengths and their individual geodesic counts. Every shortest modular word lifts to an integral shortest word of the same length. Conversely a word for a signed integral lift is modular-geodesic exactly if its integral distance is minimal in that signed fiber. For each residue, remove the contributions of its integral representatives from their individual radii, then combine the counts of the representatives of minimal length and add back one finite endpoint at that length. This calculation accounts for collisions both within and between layers. It allows the two signs of an integral translation to have different lengths.

A separate breadth-first search with the four original matrix moves verifies g_r,F_r,M_r at every radius from 0 to 28 at levels 1348, 1350, 1403, 1417, 1440, 1451, 4287 and 4300. The last is collision-free, so its complete original finite calculation also independently verifies the integral reference series at every displayed radius. The physical checks cover both extremes of the radius-28 sum of squares and all three exceptions where it drops. These calculations concern true finite original layers. Global unimodality of all original layers is still unresolved.

Run `node verify-signed-layer-statistics-through-28.mjs` for the archived cross-check, `--physical` for the eight complete finite-prefix searches, and `--replay` for the all-level integral scan. The separate length-56 principal-relation ledger gives precisely the modulus, signed systole and number of shortest relation strings for all 1,756 first folds.
