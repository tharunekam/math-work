# Seven single-maximum incidences suffice before any pivot is chosen

The first ten-plane board has no completion using only the following explicit positive requirements together with the fixed board, its mandatory secants, and the six-full omission budget:

1. Cover the six open light incidences at maximum 351.
2. Cover the one additional open incidence between maximum 1401 and light 1408.

The six lights at 351 depend on the omission pattern as follows.

| Required lights at 351 | Number of omission patterns |
| --- | ---: |
| 1424, 1284, 139, 3, 9, 297 | 11 |
| 1424, 1284, 139, 3, 432, 297 | 5 |
| 1424, 1284, 139, 9, 432, 297 | 9 |
| 1424, 1284, 3, 9, 432, 297 | 15 |

The same 1401–1408 edge occurs among the open incidences in all 40 patterns. No pivot point or radial line occurs in this test. The remaining prescribed maximum adjacencies constrain available points and ordinary secants. A selected plane may incidentally cover additional light edges. The search does not require any of those additional edges to be selected; it removes only the intersection of that plane's edges with the seven required ones.

With the compulsory maximum-light crossing rule from [PIVOT-FREE-BOARD.md](PIVOT-FREE-BOARD.md), 31 patterns already fail on maximum 351 alone. In each of the other nine patterns we checked each of the five possible single extra light incidences at 1401. The following table gives all lights whose added requirement ruled out the partial cover.

| Zero-based omission pattern | Sufficient extra lights at 1401 |
| ---: | --- |
| 1 | 1408, 139, 1, 432 |
| 4 | 1408, 139, 1, 999, 432 |
| 11 | 1408, 1, 999, 432 |
| 12 | 1408, 999, 432 |
| 15 | 1408, 1, 999, 432 |
| 18 | 1408, 1, 999, 432 |
| 23 | 1408, 1, 729, 999, 432 |
| 28 | 1408, 139, 1, 999 |
| 35 | 1408, 139, 1, 999, 432 |

For example, the edge 1401–1 is open in every pattern as well, but in pattern 12 the specified partial tests admit quadrangles [3,351,1012,1360], [1,448,1035,1401], [351,1035,1162,1424], [260,351,1076,1284], [9,351,839,1235] and [139,143,297,351]. They witness the distinction within this seven-edge test.

The complete direct rerun for 1401–1408 uses the physical ordinary-point sets of the relevant secants and the same normalized projective coordinates as the preceding independent board replay. Each of its 40 rows gives the omission index, search nodes and candidate attempts. The run exhausts 49,725 nodes and 1,262,924 candidate attempts. Run `node verify-ten-plane-board.mjs unpointed-seven` with the adjacent files `seven-spoke-cores.json` and `pivot-free-board.json`. Use the mode `unpointed-seven-alternatives` to verify the 45 alternative light choices in the table. Neither mode enumerates pivots or loads a pointed certificate. The conclusion covers this fixed board.
