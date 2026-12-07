# Three returns four ticks apart determine the complete anchored row

For the one-sided two-track recurrence, fix the initial first track white and the leftmost second-track bit black. Requiring the first track to be white at ticks 4 and 8 throughout the half-line determines the entire initial second track: its five-bit period is 10010, beginning with the leftmost site.

Encode the eight temporal bits of the first track in the low byte and the eight second-track bits in the high byte. For an old column, either choice of the next column's initial second bit determines the whole next history. Keep an edge only if its new first track is white at the intermediate tick 4 and at the final tick 8. From the left root 65280 the graph reaches 25 states. Three simultaneous rounds of removing vertices with no remaining child leave eight states. Each remaining vertex has one surviving child.

| Old state | Chosen bit | New state |
| --- | --- | --- |
| 65280 | 0 | 43690 |
| 43690 | 0 | 46284 |
| 46284 | 1 | 42920 |
| 42920 | 0 | 47818 |
| 47818 | 1 | 43948 |
| 43948 | 0 | 19146 |
| 19146 | 0 | 29836 |
| 29836 | 1 | 42920 |

The root's own bit is one, so reading the edge labels gives exactly the stated periodic word. Every prefix from an infinite surviving section follows these edges. Conversely this infinite path constructs an input with all three white sections. Any finite input through site K fixes its bits through site K−3 when K≥3, since a vertex with three further edges already belongs to the surviving graph. The number of distinct accepted prefixes at every width is at most four; from K=6 onward the counts repeat as 4,4,2,2,4 with period five. This last count includes paths ending in vertices that would die under further extensions.

This is a classification of arbitrary anchored starting profiles. It complements the positive-entropy language for a single four-tick return and the two persistent true singleton phases. The previously checked fine congruence test already excludes sufficiently large triples of true singleton first-wrap agreements at spacing four, independently of this classification.
