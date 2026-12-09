# Explicit Wilson witness and lower intervals

For each level n, the left and right factorizations of Uₙ and Uₙ+1 contain exactly n distinct primes in total. Consequently A059958(n) ≤ Uₙ and A069354(n) ≤ Uₙ+1. For each positive m ≤ Lₙ, the consecutive product m(m+1) has fewer than n+1 distinct prime divisors. Any first record that skips level n must therefore lie in (Lₙ,Uₙ]. Exact values of the record indices remain open here.

| n | Lower endpoint Lₙ | Explicit upper witness Uₙ | Largest prime in the witness |
|---:|---:|---:|---:|
| 24 | 1,800,000,000,000,000,000 | 11,633,946,302,454,493,380 | 3,373 |
| 25 | 18,000,000,000,000,000,000 | 63,802,619,805,897,502,530 | 2,411 |
| 26 | 180,000,000,000,000,000,000 | 1,891,859,025,782,808,017,649 | 313 |
| 27 | 1,601,991,297,602,767,695,658 | 52,947,359,934,592,422,422,045 | 3,517 |
| 28 | 16,725,280,171,580,233,835,800 | 1,471,233,513,262,814,351,458,485 | 1,201 |
| 29 | 177,792,166,982,737,481,308,293 | 18,278,792,879,853,273,930,993,830 | 2,939 |
| 30 | 2,003,615,966,030,675,297,856,330 | 852,499,239,793,154,549,137,029,410 | 1,951 |
| 31 | 22,932,432,907,404,912,775,664,091 | 9,678,050,031,986,329,941,647,106,329 | 5,471 |
| 32 | 268,417,245,403,886,075,431,841,150 | 10,554,943,949,396,025,018,696,859,470 | 6,733 |
| 33 | 3,164,592,651,606,078,362,870,770,337 | 9,482,179,937,586,374,370,789,191,935,179 | 27,803 |
| 34 | 38,628,776,202,971,785,578,467,849,921 | 167,794,296,636,709,341,357,863,056,769,894 | 4,833,139 |

The endpoint proofs at 24, 25 and 26 reduce to 2,871 candidate squarefree supports and 131 integer square roots. At higher indices, the lower endpoint is the greatest natural m satisfying m(m+1) < Pₙ₊₁, where Pₙ₊₁ is the product of the first n+1 primes.

The witness search splits the prescribed small primes in two. It lists the subset sums of the corresponding CRT idempotents in each part, sorts the second list, and uses binary search to enumerate residues below the current upper bound. A separate trial-division audit checked every prime in the displayed factorizations, including 4,833,139, and recomputed both neighboring products exactly. Replaying the nine positive plans examined 830,098 candidate positions and reproduced every witness at levels 26 through 34.

`node enumerate-witnesses.cjs` replays the positive searches. `ExactHigherWitnesses.lean` establishes both sequence upper bounds. `HigherPrimeFloors.lean` checks the larger primorial lower endpoints. `FiniteWindows.lean` gives the common necessary condition for an eleven-row finite search. Native verdicts and the precise commands are recorded separately when the checker completes.
