# A linear potential obstruction on the 5 by 5 board

No nonconstant linear combination of the following eight features is nondecreasing on every reachable continuing move on a 5 by 5 board. For a position with current mover A and opponent B, use the stone counts of A and B, the next allowance, the numbers of stone groups of A and B, the numbers of connected components of the complements of A and B, and the number of connected components of all empty vertices, in that order. Components use horizontal and vertical adjacency. A feature vector at the next state uses the new player to move.

The rows give changes across individual turns, numbered from one at the empty board. The trace keys D, L and O refer to the three linked, independently replayed histories. [D](../capturing-deficit-three-5x5.json) · [L](../leading-shortfall-5x5.json) · [O](../opposite-shortfalls-5x5-h7.json)

| Trace | Turn | Feature change | Weight |
| --- | ---: | --- | ---: |
| D | 10 | (1, 0, 0, −1, 2, −2, 2, 0) | 79 |
| D | 20 | (0, 1, 0, −4, 2, −6, 5, −1) | 52 |
| D | 27 | (6, −5, −2, −1, 2, 3, −3, 0) | 39 |
| D | 28 | (−9, 6, 4, 1, −2, −3, 3, 0) | 90 |
| D | 32 | (−12, 10, 3, 2, −3, −3, 3, 1) | 186 |
| D | 35 | (15, −13, −4, 0, 1, 4, −4, −1) | 210 |
| L | 12 | (1, 0, 0, −1, 2, −2, 3, 2) | 24 |
| L | 26 | (−1, 1, 0, 0, 0, 1, −1, 0) | 473 |
| O | 16 | (1, 0, 0, −4, 5, −3, 4, 1) | 28 |

The weighted sum of these nine vectors is zero in every coordinate. A nondecreasing linear functional has nonnegative increments on the selected moves. All nine weights are positive, so every selected increment must vanish. The first eight rows have determinant −28, and the coefficients of the functional must all be zero. Applying the same argument to the first nonconstant coordinate excludes lexicographic tuples of linear combinations of the eight features.

## Two turns at a time

The same obstruction holds on a 6 by 5 board if the ranking must be nondecreasing over **every pair of successive turns**, allowing either player to move first. The table lists the two turn numbers from the empty board. Each feature difference compares the state immediately before the first turn with the state immediately after the second, so the same color plays next in both states. P is the peak-drop trace and D is the 39-turn independently replayed trace. [P](../peak-drop-6x5.json) · [D](../capturing-deficit-three-6x5.json)

| Trace | Turns | Feature change | Weight |
| --- | ---: | --- | ---: |
| P | 22–23 | (1, 0, 0, 0, 0, 1, 0, −1) | 1 |
| P | 27–28 | (−10, 1, 10, −1, 1, −1, 0, 0) | 11 |
| P | 29–30 | (11, 1, −10, 2, −3, 2, −5, −3) | 5 |
| P | 30–31 | (3, 1, −2, −2, −2, −3, 0, −3) | 6 |
| P | 31–32 | (1, −1, 0, −2, −1, 0, 0, 0) | 1 |
| D | 30–31 | (1, −1, 0, −1, 1, 0, 0, 0) | 1 |
| D | 32–33 | (1, −2, 0, 0, 1, 1, 1, 1) | 9 |
| D | 33–34 | (1, 1, −3, 1, 1, 0, 1, 1) | 16 |
| D | 38–39 | (1, −2, 0, 0, −1, 1, 0, 1) | 9 |

The weighted sum again vanishes in every coordinate. The first eight rows have determinant −45. Hence every such weakly monotone linear functional is constant, as is any lexicographic tuple of them. Windows beginning with only Black or only White impose fewer inequalities, and these certificates use both starting colors. Nonlinear functions and additional information about previously captured stones also remain possible.
