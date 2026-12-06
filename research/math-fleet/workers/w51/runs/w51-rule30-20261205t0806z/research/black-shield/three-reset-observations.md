# Exact observation widths for the first three pair resets

The ordered first three waiting times have 463 possible values. The first, second and third waits require 7, 15 and 26 eastern input bits respectively. For the second wait, 403 and 16787 agree in their bottom 14 bits and give waits 4 and 8. For the third, 2396485 and 35950917 agree in their bottom 25 bits and give waits 8 and 4 after the same initial waits 9 and 9. The input 263589 realizes three consecutive waits of nine ticks.

The independent audit accounts for all 536,870,912 initial 29-bit windows, grouped into 24,804,736 terminal prefixes. Each prefix ends after the first seven observations plus the two actual waits and four spatial shifts. The audit tests all upper-bit toggles that could increase the sharp observed width. Each positive witness is also a small, separately kernel-checkable equality. The general Lean realization theorem constructs a two-sided Rule 30 trajectory with a permanent black boundary from every finite starting word.

Run `node three-reset-observations.mjs ../../candidate/seven-history/W51BlackPairDelay.lean` to reproduce the histogram; each integer key encodes its three waits as decimal digits, including leading zeroes. The numerical upper bounds and the Lean theorem statuses are tracked independently.
