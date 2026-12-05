# Consecutive gap edits at rank 16

A 16-point B₃ row starting at zero and strictly cheaper than 395/576 must differ in at least **six consecutive gaps** from each of these reference rows:

- the known incumbent [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714];
- the 15-point optimum completed by the trial value 2797, namely [0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074,2797].

A single gap edit may translate every subsequent value. This count measures a different neighborhood from the [absolute rank edits](Depth16RankEditDistance.md). The second reference need not itself be B₃ for its gap neighborhood to be enumerated.

At each rank, take the preceding chosen value plus the reference gap, or spend an edit and try every other strictly greater integer below the exact deadline. Maintain the pair sums of the chosen prefix and the bit set of its triple sums. Adding a greater x requires disjointness of old triple sums from x+old pairs and 2x+old vertices. The implementation also checks 3x directly. The prefix with zero is nonempty, so a new one-copy and a new two-copy value coinciding would already give an old triple equal to x plus an old pair by appending zero. A new one-copy value equal to 3x is similarly detected by 2x+zero. This proves the sufficiency of the checks, including repeated summands. The two radius-five trees inspect 421,980,385 and 711,626,771 candidate insertions. Both have zero admissible leaves.

The [source](depth16_gap_edits.js) and [receipt](receipts/depth16-gap-edits-radius4.json) give the commands and the radius-four pruning counts. The [radius-five receipt](receipts/depth16-gap-edits-radius5.json) records the complete strengthened searches. Five smaller fixtures ranging over zero, one, and two edits were independently checked by reconstructing every unordered triple after each insertion. This is a finite restriction on minimizers and does not raise the current global lower bound.
