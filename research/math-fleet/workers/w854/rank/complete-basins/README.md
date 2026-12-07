# First hitting times for every positive start in the four A247824 trajectories

For slopes 16 through 19, the registered map has terminal values 1,868,322, 5,439,831, 13,035,617 and 30,841,311. The original proof sources certify the forward orbit from 1. These tables classify the first time each of the 51,185,081 pairs of a slope and a positive starting value at most its terminal reaches that terminal.

| Slope | Terminal | Maximum first hitting time | Starts attaining the maximum |
| --- | ---: | ---: | ---: |
| 16 | 1868322 | 183 | 21798 |
| 17 | 5439831 | 169 | 107956 |
| 18 | 13035617 | 234 | 82379 |
| 19 | 30841311 | 231 | 27654 |

Write `p_j` for the jth prime, starting at 2. For a target value b between 2 and the cap and a positive slope k, the smallest positive start which reaches at least b in one step is the smaller of b and

`max(1, floor((p_(b-1) + 20868473) / k) + 1 - 1322164)`.

Indeed, a start smaller than b must have at least b−1 primes strictly below its argument. This happens as soon as the argument exceeds p_(b−1). The natural-number subtraction in the argument does not affect this strict positive threshold. Monotonicity makes the set of qualifying starts an upper interval. Starting at a fixed terminal and applying the one-step inverse repeatedly therefore supplies the exact cut after every number of iterations. Adjacent cuts give the disjoint first-hitting-time ranges in `all-starts.json`.

Run `node replay.cjs` to regenerate the computation in memory and compare the numerical and certificate sources with their checked-in bytes. A packed global sieve with indexed prime selection computes the cuts. A separate segmented byte sieve verifies 3,913 strict prime counts, and binary search independently checks the division formula at each transition. The 817 original forward rank rows match.

The 11 BasinRanks modules bind 1,628 boundary rank equalities to 255 blocks of the original stock-accepted slope-19 sieve. `Basin.lean` proves the general two-endpoint transition rule. `RegisteredBasins.lean` applies it to the four full tables. These new declarations await their independent Lean run. The prior original slope-19 proof and the signed 16–17 proof remain the input evidence.

The registered forward map is from @Wrosoly's formalization of Khai-Hoan Nguyen-Dang's counterexample to Zhi-Wei Sun's conjecture. The segmented sieve and population count are due to @tushargupta-hy. The slope-19 input is Git blob `4116a25e8b325170e6470d49e44827119d24b8a8`, stock run 47722870712.

`AllPositiveStarts.lean` extends the formula to every positive start and every natural iteration count. Above the terminal, the map's lower bound by its input prevents a return. Past the last stored threshold, the fixed terminal preserves the answer. The independent finite-model check in `all-positive-controls.cjs` compares 4,838,564 actual iterates for all 23,713 monotone extensive maps on positive chains of length at most ten. It separately accounts for 35,072 fixed terminals with a smaller fixed point below them.

`node all-forward-edges.cjs` computes every one of the 51,185,081 actual forward edges. It recovers all first hitting times independently by descending from the terminal and compares the resulting 817 maximal constant intervals with the inverse thresholds. Its outputs include every interval, the full distribution by hitting time, and a rolling signature over all evaluated ranks, successors and stopping times. The four stopping-time totals are 300,861,364, 816,828,892, 2,755,685,303 and 6,263,069,394. The descending calculation evaluates each edge once and accounts for all 10,136,444,953 iterations across the starting values.

The four `sharpDeadline` declarations state that 183, 169, 234 and 231 are respectively the least common deadlines for all positive starts up to their terminals. The uniform upper bound uses terminal absorption, and sharpness uses the computed first visit from 1.

`RankThresholdInverse.lean` expresses the one-step threshold using the explicit indexed prime, and iterates this expression to give the least positive qualifying start for any finite horizon. Its hypotheses allow every positive slope and every positive target at most the registered cap. Its three declarations are staged for the next native run. The finite model in `rank-inverse-controls.cjs` independently checks 3,000,564 comparisons and 37,044 exact least-start conclusions across 432 parameter choices, including clipped and truncated cases.
