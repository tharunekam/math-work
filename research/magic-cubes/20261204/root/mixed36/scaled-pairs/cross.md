# Cross-matching the three sources of rational cube differences

In addition to the comparisons within each collection, every oriented ratio from the height-250 pool was compared against both the published-rank and the specialized-strip pools, and every published-rank ratio was compared against every specialized-strip ratio. No cross-collection pair supported even two common lower roots at a non-degenerate positive relative scale. The height-150 run, whose generator combinations differ, is an independent experiment.

The index and query counters are per packet. A complete index is reused for each 1,050-strip query slice. Consequently repeating an index does not enlarge the input population. Each candidate uses the exact cross-multiplication and full scale-intersection checks in `search.cjs`.

Run `node cross.cjs small-published 0`; for each i from 0 through 3 run `node cross.cjs small-special i` and `node cross.cjs special-published i`. The attached output records all 108 fingerprint shards.
