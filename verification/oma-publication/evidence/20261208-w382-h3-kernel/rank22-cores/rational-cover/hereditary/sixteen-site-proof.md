# A sixteen-site sufficient condition

Let a subset of the integers from 1 through 90 contain no four-term arithmetic progression. Suppose it contains 5, 6, 8, 10, 21, 22, 25, 26, 32, 33, 34, 37, 39, 42, 44 and 45. Then it contains at most 17 integers from 46 through 90.

The capacities of intervals of lengths 20 and 24 are 12 and 14. Use the six four-term progressions beginning at 3, 5, 6, 8, 22 and 34 with respective differences 29, 28, 27, 26, 22 and 10. Count the last progression twice. Also count the consecutive intervals 66 through 85 and 67 through 90 once each. The total counted occupancy is at most (7\cdot3+12+14=47).

The occupied sites on the left contribute 13 to this count. The only other left contribution is the optional site 3. On the right, every position of weight below two completes a progression with three of the specified occupied left sites. Each such position must be absent; the 16 explicit progressions are given in `sixteen-site-rows.json`. All remaining right positions are counted twice. Thus the counted occupancy equals 13 plus twice the number of occupied right positions plus the indicator of site 3. The right-side count is at most 17.

The stand-alone Lean source includes the elementary interval-capacity argument through length 24 and all six progression exclusions. It is a separate sufficient condition within the H3 analysis.
