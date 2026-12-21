# Two-pass coloring of the original Erdős 19 hard models

Sorting the large block masks fixes the row order. Give spoke {12,i} color i. An ordinary block begins with every label corresponding to a point it does not contain. Choose the first remaining block with the fewest available labels and give it the first available color. Delete the chosen color from every intersecting ordinary block. The first pass uses labels 0 through 11. If it exhausts a domain, restart with labels (7i) mod 12.

The original corpus contains 8,931 distinct hard geometries on twelve sites, in ranks six through eleven. The first pass colored 8,853 families and the second colored all remaining 78. The generated assignments were checked at 496,692 physical blocks and 4,673,502 intersecting pairs. Every point pair has exactly one physical block. The color code hashes and the counts by rank are in `original-receipt.json`.

The six geometry packets occupy 94,359 bytes and contain no color assignments. A page begins with an empty predecessor. Each row stores one hexadecimal digit for the number of shared initial masks, followed by the remaining twelve-bit masks. Fields are read from the low end of the page word. Each rank was independently expanded and compared as a set against the original W632 geometry list.

`E19TwoPassGreedy.sound` turns a successful independent `E19Packed.Fast.quick 12` check on generated digits into the portfolio's standard palette theorems at both twelve and thirteen colors. `E19GreedyPaletteBridge.covered` has the existing coverage interface. The native action checks each of the 560 pages with the pinned stock Lean 4.33.1 kernel and builds `E19AllGreedyPalettes.checked` and `E19AllGreedyPalettes.covers` if all pages pass. The empirical totals above and the final theorem's native receipt are recorded separately.

For numerical replay, check out math-work at `72dcb59b57adc64d1d728485c065d18789731e6c` in LOWER and `c8387a858fde3a71b525dd0ccb140ab2ff8c7bcc` in UPPER, then run `python3 -I verify-original.py LOWER UPPER output`. This reads the original masks, regenerates all colors with Node and independently checks the physical family in Python.
