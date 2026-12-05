# Forcing two and three eastern cells from a finite column history

A boundary word lists bits chronologically at one fixed spatial column. Its output is read immediately afterward, beginning one cell to the east. In the integer codes the first eastern bit is bit zero.

| Eastern width | Shortest length | All words of this length forcing the whole output | Eastern output in spatial order |
| --- | --- | --- | --- |
| 2 | 9 | `111111110`, `111111111` | `11`, `01` |
| 3 | 14 | `00110000000000`, `00110000000001` | `101`, `001` |

`W51EasternSynchronization.lean` tracks the first six eastern cells. It permits either value of the seventh cell at every tick. It proves the four upper implications for arbitrary Rule 30 evolutions, placements, and starting times.

For width two, `W51NineWitness.lean` contains two observations for each of the 512 length-nine words. Both observations are genuine singleton occurrences by age 320, at columns between −32 and 32. Their two-bit outputs differ for every word outside the two listed. The theorem `no_shorter` supplies two conflicting physical continuations for every shorter word. These declarations await the stock Lean checker.

For width three, an exact independent singleton search exhibits two distinct triple outputs for every one of the other 16,382 length-fourteen words by time 29,670 at columns between −512 and 512. Any shorter word can be extended at its beginning by a suitable prefix to avoid both exceptions. The width-three lower bound is at the numerical-verification stage. The two upper implications are staged in Lean.

Run `python3 check_sync.py --verify .` to reconstruct all four six-cell certificates with individual Boolean updates, check the 1,024 recorded width-two observations, and regenerate the complete width-three lower bound from the singleton seed.

The nine-black implication and its iterated alternating shield already appear in the sponsor kit as `Rule30BlackRuns.nine_black` and `Rule30BlackRuns.black_shield`. The kit also explicitly observes that eight black ticks are insufficient. `Rule30WhiteTenWall` and `Rule30WhiteEighteenWall` prove capture and readout laws under hypotheses on successive run lengths. The catalogues above classify the forcing words at fixed finite lengths and give physical counterexamples to all other words. No priority claim is made. [Official prior source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean)
