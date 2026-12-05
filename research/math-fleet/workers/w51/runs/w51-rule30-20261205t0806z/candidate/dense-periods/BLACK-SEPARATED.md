# Periodic white bursts after nine black ticks

Consider independently chosen binary bursts that have length one through six and start and end white. Separate consecutive bursts by at least nine black ticks. Just before each white tick, read the first eastern cell.

Of the 32 possible bursts, 21 determine that eastern reading at every white tick. The following strings list the burst itself, after the black separator.

| Length | Predictable bursts |
| --- | --- |
| 1 | `0` |
| 2 | `00` |
| 3 | `000`, `010` |
| 4 | `0000`, `0010`, `0100`, `0110` |
| 5 | `00000`, `00010`, `01100`, `01110` |
| 6 | `000000`, `000010`, `000100`, `000110`, `001010`, `001110`, `010110`, `011000`, `011010` |

`W51BlackSeparated.lean` verifies the 21 distinct white prefixes on an arbitrary six-cell eastern strip, with a free seventh cell at every tick. Suppose the singleton center eventually repeats with period p and its late white ticks all occur in supported bursts. At each such tick the preceding nine to fourteen center bits recur p ticks later. The determined eastern reading recurs as well. At black center ticks the effective gate is already one. This makes the whole effective gate eventually p-periodic, contradicting the physical masked-column theorem. The argument permits arbitrary changes of burst and separator length, and only assumes the stated support at white ticks.

For each remaining burst, `W51BlackBurstWitness.lean` gives two actual singleton occurrences of the complete nine-black prefix and burst, with opposite eastern colors at the same white tick. All 22 occurrences fit by age 723 within columns −470 through 470. The complete list and independent per-cell and finite-strip replay are in `check_separated.py`. Run `python3 check_separated.py --verify .`.

The sponsor's `Rule30BlackRuns.nine_black` gives the initial white–black eastern pair. `Rule30BlackRunBlocks.no_black_run_block` uses a certified single block repeated after a black run; `Rule30FiniteBlackRunBlocks` extends that argument to initial configurations with a leftmost black cell. The calculation here checks every candidate burst through length six against a nine-tick separator and supplies actual singleton counterexamples for the eleven unlisted bursts. These sources await a clean stock-kernel receipt. [Sponsor block theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/lean/Ruliology/CellularAutomata/Rule30BlackRunBlocks.lean)
