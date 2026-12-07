# Consecutive labels 4 through 28 and their 190-square complement

The area of labels 4 through 28 totals 90². At prefix 50 the remaining labels are 1, 2, 3 and 29 through 50, of total area 190². The latter inventory cannot tile its square. This excludes that particular two-square partition even if the first square has a non-slicing tiling.

## Boundary argument

W844 supplied the initial small-tile boundary obstruction. Consider the bottom 29 unit rows. The three small tiles occupy at most 2+3+4=9 distinct rows combined, so choose a row y in this band meeting none. Every tile meeting y is big and occupies at least 29 columns; at least one column of that tile avoids all small tiles, since the union of their occupied columns also has size at most nine. In this column the bottom cell belongs to a big tile. Its height is at least 29, so it covers the chosen row. Uniqueness at the common cell identifies it with the original tile. Each tile seen at y therefore starts at the bottom and covers all 29 rows throughout its horizontal interval. Those intervals cover the entire width. Rotation or reflection gives the corresponding statement on all four sides. Every small tile must lie inside the central half-open square [29,161) × [29,161).

## Exhaustion

The event projection enumerates each possible set and orientation of tiles on the lower edge. At a shared upper coordinate it replaces the released total width using an unused oriented subset of equal width. Every integer tiling induces such a projection. Vertical reflection permits the largest tile's center in the lower half. Only the proved small-tile margin and necessary height/subset-width restrictions are used to exclude choices before reconstruction. An interrupted first-boundary ordinal is restarted in full. All 19,527 eligible lower boundaries were exhausted; across five runs the solver visited 10,404,609 event nodes, including restarts. Zero entire one-axis profiles survived. The replay command is `node 190-margin-event.mjs`. The JSON includes twenty exact previously constructed rectangular positive controls and separate aggregate-tile checks. The formal source BoundaryBand.lean expresses the general incidence argument; its external kernel-verification receipt is recorded separately when available.

## Historical geometric coverage

The replay authenticates all 105 source blobs for the published 1,452,589-mask square catalogue. Exactly four physical square inventories are disjoint from labels 4 through 28. Testing all prefixes through the maximum catalogue label 280 and arbitrary disjoint collections of those four gives no complete cover. The only additional single-square area continuation is prefix 50 with empty auxiliary collection and residual side 190, ruled out above.
