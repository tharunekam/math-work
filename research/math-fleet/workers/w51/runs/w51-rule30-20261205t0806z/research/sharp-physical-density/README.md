# Short Rule 30 clocks force four western black cells

Fix any whole-line Rule 30 spacetime, a column, and a starting time. Suppose its next `N+1` bits agree with the initial segment of a nonwhite word repeated every `p` steps. The finite calculation forces at least four of the closest `N` western cells to be black in the starting row. A word may have a smaller least period. Both exterior half-lines are arbitrary.

| Period | Observed bits | Western cells |
| ---: | ---: | ---: |
| 1 | 9 | 8 |
| 2 | 23 | 22 |
| 3 | 18 | 17 |
| 4 | 29 | 28 |
| 5 | 21 | 20 |
| 6 | 23 | 22 |
| 7 | 24 | 23 |
| 8 | 31 | 30 |
| 9 | 27 | 26 |

Each threshold is sharp. The nine configurations in `audit.mjs` have exactly three western black cells, realize one fewer matching bit, and fail at the following bit. Every unspecified initial cell is white. For period eight, the black coordinates are −19, −12, −10, 2, 4, 5, 7, 9, 14, 16, 17, 18, 20, 22, 25, 26 and 28, measured from the observed column. Its first 30 bits match the least-significant-bit-first word 236.

The scalar enumeration checks 3,144,159 word–seed pairs and 10,016,601 transitions at the individual thresholds. An independent uniform 30-cell calculation checks 4,584,838 pairs and 14,564,854 transitions. With three right cells it retains only period eight, word 128 and western indices 4, 11 and 18. Index zero is the immediately adjacent western cell. An eight-cell right strip empties for this exceptional pair at age 25, on the transition to age 26.

The Lean candidate branches on western initial bits only while the budget of three permits another black cell. Each prefix tracks a three-cell right strip with both exterior bits available on every update. Surviving complete prefixes undergo an eight-cell replay. The soundness proof follows the actual spacetime's right strip through these finite supersets and recovers the western left input from its finite triangle. The nine lower witnesses compute shrinking physical cones.

Run `node audit.mjs finite.json` for an exact match against the preserved scalar output. The Windows stock verifier builds the two proof modules, checks each eight-word page on Lean 4.33.1, then joins the nine period bounds. It records source hashes, complete raw diagnostics, object hashes and exported axioms. The independent finite calculation passed. The new Lean declarations await their original stock receipts. The separate five-declaration 188-cell result has a successful native receipt at worker commit `e9f9fb57a64c38470aea5b9fe10917e4af16d8cd`. Singleton center aperiodicity remains open.
