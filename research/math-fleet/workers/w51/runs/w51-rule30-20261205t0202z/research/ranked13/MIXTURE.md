# Repeated pulse schedules with at least seven whites

The candidate center consists of the core `101011` followed by q white ticks, where q can change from block to block. Assume the sequence of gaps has any common positive period in block count and q≥7 throughout. The following finite-transducer calculation rules out the resulting periodic tail in the singleton. This extension currently has an exhaustive Python certificate. The separate Lean module treats the single gap q=7.

For each of the 256 possible states of the eight eastern cells at a block start, retain every attainable pair consisting of the masked observations and the ending state. Every tick allows either exterior bit at site 9. The first ten recorded bits cover the six-bit core and the first four white ticks. At that point site 1 is black for every starting state and every exterior tape. It remains black during any further white padding because its update is then its current value OR the bit at site 2. Hence every remaining masked observation in the block is one.

The complete relation indexed by initial state and first-ten-bit output is exactly the same at q=22 and q=26. Each further white tick applies the same image operator. Thus an arbitrary gap can be represented exactly by itself up to 25, or by 22, 23, 24 or 25 according to its residue from 22. Two walks compared under a common gap have the same number of trailing ones even if the relation uses a shorter representative.

Form the graph on the 256 block-boundary states by taking the union of its edges over the 19 representative gaps 7 through 25. There are exactly two strongly connected components containing a cycle. Their sizes are 38 and 6. Every closed walk stays in the one component containing its starting state. From each diagonal pair (x,x) in such a component, compare two paths taking the same gap at each step. Remember if their ten-bit records have ever disagreed. In the 38-state component the exploration reaches 1,326 augmented pairs from each diagonal; in the six-state component it reaches 22. No exploration returns to (x,x) after an output disagreement. The six exceptional states are 1, 59, 91, 97, 127 and 225. A gap of at least 11 already prevents a path from staying in that exceptional component.

For a periodic gap schedule, sample the physical singleton strip at the starts of complete schedule periods. Some eight-bit state recurs arbitrarily late. Choose three such occurrences T<U<V with V−U≥U. The finite western left edge forces a disagreement in the masked observations between T+k and U+k at some k<U, since the future centers agree. The two segments A from T to U and B from U to V are closed block walks at the same strip state. Their lists of prescribed gaps are each repetitions of the same schedule. Thus AB and BA use the identical sequence of physical gaps; their lengths agree and their masked observations differ at tick k. This is one of the forbidden returns of a pair from diagonal to itself. Starting the three visits at the boundaries of a whole period ensures the swap preserves every cut and every gap label.

Run the following from this directory to reproduce the independent checks.

- `python3 check_mixture.py` reconstructs the relations, their first repeat, the strongly connected components and the paired reachability results reported in `mixture.json`.
- `python3 replay_mixture.py` checks every packed endpoint/observation relation at all 23 gaps from 4 to 26, for every starting state. This independent representation uses tuples of physical Boolean cells, not packed integer states. Its 5,888 equality checks are recorded in `scalar-replay.json`.

The finite-strip and ranked-mask methods build on the Rule 30 Prize Kit, including its stratified checkers and doubled-period soundness bridge. The earlier kit lists the pure core `101011` with at least nine leading whites. The finite masked separation argument is also used by the canonical R1 reduction. This calculation allows mixed schedules and a seven-tick minimum. An exhaustive historical priority check has not been established. [Stratified strip certificates](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30StratifiedStripCertificates.lean) · [Padded words](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30PaddedWords.lean) · [R1](https://github.com/lefttosolve2/open-math-agents/blob/bb111c1c3dcaebd3f8dc9819dd22c6f51ce28158/reductions/Rule30.centerColumn_not_eventually_periodic.R1.lean)


At gap six the same finite-strip inference encounters an explicit obstruction. For the repeating wall `101011000000`, two admissible 84-tick walks begin and end at the 16-cell strip state 30205 in the same wall phase. Their masked outputs at tick 66 are zero and one. Concatenating the two return walks can therefore encode an arbitrary sequence on a subsequence of the visible signals. Projecting them gives the same obstruction at every positive width through 16. The external tapes are in [the gap-six certificate](gap6-loop.json).

## Four hidden modes in the exceptional component

The 38 ordinary states all give the same first-ten masked bits, encoded by the integer 1013 with the earliest bit least significant. Inside the exceptional component, collapse the six states to A={1}, B={59,91}, C={97,225}, D={127}. Their respective ten-bit codes are 565, 957, 949 and 1021. The table records every possible endpoint mode for a path that stays in the component.

| Start | q=7 | q=8 | q=9 | q=10 | q≥11 |
| --- | --- | --- | --- | --- | --- |
| A | B | — | D | A or C | — |
| B | D | A or C | — | — | — |
| C | D | A or C | — | — | — |
| D | C | — | — | — | — |

Two runs that start in the same mode can first split only into A and C. Their next common admissible gap must have length seven; that sends them to B and D. From B and D, or C and D, the only common choice is again seven, after which the unordered pair is C and D. Thus two mode paths on the same gap schedule never rejoin after separating. This replaces the pair graph in the earlier argument by a five-mode calculation, including the ordinary component.

Under a periodic gap sequence, choose six aligned occurrences of one recurrent mode. If every pair of those paths eventually had different modes, they would all be permanently different after the largest of their first differences. Only five modes exist. Hence some pair of aligned starts has equal modes forever and equal masked observations throughout. The finite western left edge rules out these equal futures.

The finite physical certificate tracks the smallest possible initial rank at a given phase and current strip, for each initial mode and a Boolean flag indicating whether any masked observation has disagreed with the prediction. Unreachable histories receive the value four. A legal tick can only lower that minimum; at every allowed block end, the final strip rank is at most that minimum. If the original and final ranks agree, all comparisons are equalities. The flag is then false and the endpoint obeys the mode transition table. Thirty-two phases suffice because the complete relation repeats every four waiting ticks after phase 28. The Lean sources trace the actual ninth site and the actual eight-cell window at each update. The reported Actions receipt determines which exact sources have been kernel-checked.

Run `python3 check_modes.py` to regenerate `modes.json`. It checks the physical classification and observed codes for every representative gap and exhausts all 3,125 five-way control, start-pair and end-pair choices. Run `python3 make_gap_tables.py` to reconstruct the packed minimum-rank tables used by `Rule30GapTables.lean`. Its 144 distinct packed rows cover all 163,840 phase, mode, flag, strip and exterior-input combinations. `Rule30GapInstances.lean` supplies the final physical implication.

The smaller six-white gap has distinguishable return walks even in a width-16 strip. The two tapes in `gap6-loop.json` return to state 30205 after 84 ticks of the repeated wall `101011000000`. Their masked outputs at tick 66 differ. Narrower strips inherit these loops by projection.
