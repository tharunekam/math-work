# Alternating Rule 30 cones counted by initial interfaces

An interface is an edge between different colors in the starting row. Its two distant tails may have different constant colors. When both neighboring edges are quiet, the entire three-cell neighborhood is constant and the next cell is white. If a row has finitely many interfaces, one tick therefore gives finite support. Its second tick preserves finite support and restores the initial phase of a black-start alternating center.

Conversely, a change across the edge from p to p+1 forces at least one black output at p+1 or p+2, by the Rule 30 truth table. Thus the one-step image has finite support exactly when the initial row has finitely many interfaces.

This gives an exact reformulation of the sponsor's coupled period-two conjecture CQ01. Excluding finite-support configurations with an alternating center is equivalent to excluding every initial configuration with finitely many interfaces and an alternating center. To encode all such configurations, start at the center and record successive interface indicators outward on the west and east in bit positions 0,1,2,3 and so on. The starting center and these two lists determine every cell by successive Boolean addition. The portion of the row seen through tick h depends only on the first 2h indicators.

The worker's finite-population compactness theorem now applies to the number of changes. CQ01 is equivalent to the existence of a finite failure horizon for each budget of interfaces. The Lean files under `candidate` formalize the finite-interface equivalence, the encoding, the compactness step and the exact finite search. Their checker records will report which files the kernel has accepted.

Two independent numerical procedures have certified the following sharp first impossible horizons for the black-start alternating trace.

| Initial interface budget | First failing physical tick |
| ---: | ---: |
| 0 | 2 |
| 1 | 3 |
| 2 | 8 |
| 3 | 9 |
| 4 | 11 |
| 5 | 16 |
| 6 | 18 |
| 7 | 23 |
| 8 | 25 |
| 9 | 36 |
| 10 | 37 |
| 11 | 39 |
| 12 | 43 |
| 13 | 45 |

The first procedure grows both sides of the cone, enumerating the eastern bit and recovering the western bit from left-permutivity. The second starts from the all-black row and enumerates sparse flips of the two outer tails. Once a completed candidate first disagrees at time t, only a newly chosen edge within that t-step cone can change the failure. The receipt includes all frontier sizes and one explicit physical row surviving through the preceding time for each budget. It also gives the number of states visited by each procedure. The values above do not settle unbounded budgets.

The separate balance lemma counts the next black population exactly. On a periodic spatial row, twice the new black count plus four times the number of previously isolated white cells equals three times the previous interface count. It follows by summing the eight local Rule 30 cases and accounting for the two interval endpoints.

A direct enumeration over all 32,766 binary rings of widths one through fourteen checked 425,986 cells against that identity.

The separate ternary-state lemma studies an arbitrary preperiodic zero-boundary wall column. For onset T and positive temporal period p, encode each adjacent pair of columns over T+p times, using three digits. When the inner column is black its next outer neighbor is already determined by the inner column one tick later; when it is white the neighbor supplies one binary choice. Two equal codes therefore reproduce the two entire columns, including the preperiod, and all columns farther west by the sideways rule. A pair repeats within the first 3^(T+p)+1 positive depths. The sponsor's `Rule30SidewaysAttractors` proves the three-symbol image count for circular time words and vacuum isolation; this argument retains the entire temporal preperiod in the resulting spatial recurrence. The separate numerical replay checks 3,586 finite histories and 237,046 direct scalar samples.

The sponsor’s Mathlib companion already proves that an eventually white right tail has exactly two preimages, one white and one black sufficiently far right. Its inverse uses the same left-permutive rule. The interface argument above uses the two neighboring-output inequalities on the full line and applies them to both tails and to the coupled period-two conjecture. The background preimage classification is [Rule30Equivalents.Preimages](https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa1a764f0b208cb6de174422dfcc345dfdd/equivalents/Rule30Equivalents/Preimages.lean).

The pinned sponsor source is [Rule30PrizeKit at 86e18fa](https://github.com/WolframInstitute/Rule30PrizeKit/tree/86e18fa1a764f0b208cb6de174422dfcc345dfdd). The canonical singleton-center theorem remains open.
