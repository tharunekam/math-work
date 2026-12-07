# Repairs of the first 376-square packing missing 52

The first two squares are the 350 and 282 boards in `../../379x378.json`. The 37 rectangles in `../99-missing-52.json` cover 138,620 unit cells of the 376-square. The 52 × 53 oblong supplies the remaining 2,756 cells.

Any completion changes at least eleven of those 37 placed rectangles. A change includes a rotation or translation that changes its footprint. This bound concerns the displayed placement.

Both replays use the following necessary condition. If every placed tile sharing a positive-length edge with a connected empty component keeps its footprint, every tile that fills any cell of that component must fit entirely inside it. Its cells are edge-connected. Its area contributes to the component's area and at least one orientation fits its bounding box.

The first implementation branches on necessary releases as the components merge. The second rasterizes the original squares and tiles, obtains the initial cuts independently, and enumerates every admissible set of exactly ten releases. Every solution with fewer releases would also be allowed by a superset of size ten. Across 95,490 sets, 95,413 fail component area and dimension tests. An exact first-empty-cell placement search exhausts the other 77 sets in 516 states. The independent implementations reproduce the latter two counts.

Run `node replay.mjs` from this directory or by absolute path. The replay checks 30 known positive recoveries on the two complete squares. The file `327-seed-orders.json` records 327 other valid 99-label packings with the same first two boards. Their coordinates follow by longest paths in the two saved orders. The eleven-release bound concerns only the original placement in the proof.
