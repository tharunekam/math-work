# Forcing two and three eastern cells from a finite column history

A boundary word lists bits chronologically at one fixed spatial column. Its output is read immediately afterward, beginning one cell to the east. In the integer codes the first eastern bit is bit zero.

| Eastern width | Shortest length | All words of this length forcing the whole output | Eastern output in spatial order |
| --- | --- | --- | --- |
| 2 | 9 | `111111110`, `111111111` | `11`, `01` |
| 3 | 14 | `00110000000000`, `00110000000001` | `101`, `001` |

`W51EasternSynchronization.lean` tracks the first six eastern cells. It permits either value of the seventh cell at every tick. It proves the four upper implications for arbitrary Rule 30 evolutions, placements, and starting times.

For width two, `W51NineWitness.lean` contains two observations for each of the 512 length-nine words. Both observations are genuine singleton occurrences by age 320, at columns between −32 and 32. Their two-bit outputs differ for every word outside the two listed. The theorem `no_shorter` supplies two conflicting physical continuations for every shorter word. These declarations await the stock Lean checker.

For width three, scanning the entire physical row gives the exact first complete age of 3,934. At column 504 the fourteen readings beginning at age 3,920 have code 8,198. Earlier occurrences all had eastern triple `001`; this occurrence produces `010`. Every other word outside the two exceptions has two distinct triple outputs by age 2,683. The earlier window restricted to columns −512 through 512 reaches full coverage at 29,670. All 32,768 witness records for the improved bound fit between columns −2,634 and 2,634 and start inside or to the right of the western edge.

`W51ThreeRows.lean` checks 123 stride-32 row anchors and a sparse cache of 1,120 rows against the defining singleton recurrence. `W51ThreeWitness.lean` contains 64 pages of 256 words; each entry has the two records. The initial calibration checks pages 0, 32 and 63. The complete source adds the other 61 pages and interprets them without a finite-certificate hypothesis. A separate bit-mask test covers every spatial position before the last witness: all 1,345 earlier occurrences, across 1,066 starting times, have triple `001`. At time 3,934 exactly one position realizes that driver; it is column 504. `W51ThreeResult.lean` derives the full classification, every shorter-word counterexample, and the sharp age from the checked pages and physical row masks. All 557,056 individual witness bits and every earlier mask agree in independent numerical checks. The full tree awaits its stock-kernel receipt.

Run `python3 check_sync.py --verify .` for the four six-cell certificates, 1,024 width-two observations and restricted-window width-three search. Run `python3 check_witness_data.py --verify .` to rebuild the row data and audit all 32,768 width-three witnesses. Run `python3 all_columns.py --verify-banks .` to search every spatial column and regenerate all 64 binary witness pages from the singleton seed.

The nine-black implication and its iterated alternating shield already appear in the sponsor kit as `Rule30BlackRuns.nine_black` and `Rule30BlackRuns.black_shield`. The kit also explicitly observes that eight black ticks are insufficient. Its `Rule30FiniteBlackRuns.nine_black` handles arbitrary initial configurations. `Rule30WhiteTenWall` and `Rule30WhiteEighteenWall` prove capture and readout laws under hypotheses on successive run lengths. The catalogues above classify the forcing words at fixed finite lengths and give physical counterexamples to all other words. No priority claim is made. [Official prior source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean)
