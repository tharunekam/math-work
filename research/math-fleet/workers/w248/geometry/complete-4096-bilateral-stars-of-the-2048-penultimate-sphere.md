# Exact bilateral marked stars above the penultimate 2048 sphere

For every one of the 1,712 preimages of the signed level-2048 sphere at radius 53, determine individually which of its eight original left/right marks decreases the signed distance in G(4096). Altogether there are 6,032 distinct neighbors. Their full four coordinates and true distances are in the companion physical table.

| Signed 4096 rank | Above base rank 52 | Above base rank 54 | Total |
| ---: | ---: | ---: | ---: |
| 52 | 3,662 | 0 | 3,662 |
| 54 | 1,228 | 108 | 1,336 |
| 56 | 962 | 36 | 998 |
| 58 | 36 | 0 | 36 |

The computation covers all eight lifts at each of 736 different matrices of the 1,652-element base rank 52, and all eight at each of the 18 level-2048 terminal matrices. The 144 terminal lifts agree individually with the independent integral-witness computation e0d2706f3c439ac48434030adb76f42f0cc566b6.

The 36 at radius 58 are exactly the matrices +/-T^(+/-k) for k in {64,510,518,818,1042,1260,1294,1952,1958}. None agrees with any of the ten previously counted signed principal-kernel and negative-kernel radius-58 matrices from 657e74e19658e9b5371c849c7823bfee50d91a3c. Thus the full original sphere at 4096 has at least 46 matrices at radius 58.

| Source signed rank in G(4096) | Sources | Every right mark decreases | Every left mark decreases | All eight decrease |
| ---: | ---: | ---: | ---: | ---: |
| 53 | 1,230 | 416 | 416 | 296 |
| 55 | 278 | 48 | 48 | 48 |
| 57 | 204 | 164 | 164 | 164 |

## Recovering finite neighbors from integral geodesics

Suppose a finite matrix g has distance h. A right mark a satisfies |ga|=h-1 exactly when some shortest integral lift W of g, |W|=h, has |Wa|=h-1. If the finite neighbor is closer, lift one of its shortest spellings to an integral product V and take W=V a^-1. Its length is at most h and reduction to g gives the reverse inequality. Conversely, reducing a shorter Wa gives a finite shortening. Apply the same argument on the left. Even-level parity rules out equality of two adjacent distances, so every other mark gives distance h+1.

The exact eight anchor-search lanes of a14b2022418230435b75523704eccdc610a40ebf cover all signed integral representatives through height 59 at each of the 1,712 sources, all of which have height at most 57. The new marked reducer records **every** integral representative at the corresponding true minimum, and unions all shortening directions. Its 24,536 representatives contribute 1 to 40 minimizing integral matrices per rank-53 point, 1 to 65 at rank 55 and 8 to 66 at rank 57. The eight bits refer in order to right T,T^-1,S,S^-1, then left T,T^-1,S,S^-1. Concrete four-coordinate multiplication and repeated-neighbor agreement reproduce all 6,032 outputs. All eight lifts of every covered base matrix occur, and every independently recorded terminal lift has the same distance.

The signed radius-57 local maxima sit in a proper subset of G(4096). The global diameter and unrestricted adjacent ranks need additional fibers. To repeat the witness exhaustion run `node geometry/count-bilateral-marks-over-2048-penultimate.mjs i` for i=0,...,7. Then `node geometry/verify-bilateral-penultimate-stars.mjs --json` reconstructs the physical table. The raw mark files are under geometry/borel-census/4096-bilateral-penultimate.
