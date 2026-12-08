# Physical rank-23 half-board census and affine continuations

For a four-term-progression-free subset of a 45-point interval, exactly 2,892 subsets have 23 points. Each of the 2,892 has a checked collection of affine interval inequalities that bounds any progression-free completion on 90 sites by 40 points overall. This gives an independent finite numerical proof of the H3 inequality. The native Lean proof obligation is still open.

## Enumeration

A 23-point subset has strictly more than half its points in exactly one parity. On the 23 even and 22 odd positions we independently enumerate each mask, retain the masks that contain no four-term progression, and keep ranks at least 12. A progression with even step lies in one parity. For each progression with odd step, if its two sites of the fixed parity are selected, choosing both remaining sites is forbidden. We construct the graph of all such exclusions and search for independent sets with the required cardinality in the other parity. The search branches on including or excluding one remaining vertex and also rejects monochromatic four-term progressions. The resulting 1,920 even-majority and 972 odd-majority boards reproduce precisely the 2,892 distinct certificate keys. There are 168 odd-step progressions on the 45 sites.

## Terminal inequalities

For each first-half board the source encodes a binary tree of conditions on right-half sites. The independent decoder walks 446 splits and checks 3,338 terminal inequalities with 89,997 weighted affine rows. Every row is a genuine arithmetic interval on the 90 sites. The maximal allowed populations for every interval width in the row bank were independently reproduced by induction through width 29. We calculate the row coefficients directly by visiting the sites of each interval. The smallest integer slack in the strict rejection of total population 41 is one. All 121 outer packets end at zero, and all 2,892 inner payloads end at their common delimiter value one.

The physical census uses a different enumeration from the candidate's 335 parity-matching packets. It determines independently that the continuation witnesses cover every required left half. Reflection about the midpoint gives the result for a high right half. Source `d5a7b5a8850ac1c1c8d59bee02e46b24dbf76f1c`. Run `node replay.mjs /path/to/H3.lean` for the full receipt.
