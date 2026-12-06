# Square tilings by distinct consecutive-sided oblongs

For a square dissection with positive integral coordinates, order its horizontal boundary levels from bottom to top. Direct one edge from the lower to the upper level of each tile. Every internal level has an incoming and an outgoing edge because the widths ending and starting there agree. A third parallel edge would repeat an oblong label. Every level except the top starts at least one tile, giving at most one more level than there are tiles.

Write the level heights as (y_v). The width of an edge from (u) to (v) is (y_v-y_u+e), where (e) is either 1 or −1. At an internal level, equating incoming and outgoing widths gives the ordinary graph Laplacian with a forcing term equal to the outgoing signs minus the incoming signs. Ground the bottom at zero and set the top level to the unknown square side (S).

The interior Dirichlet matrix is positive definite since every interior vertex has a decreasing path to the bottom. The integer adjugate gives each level in the form ((a_v S+b_v)/D), with (D>0). At the top the sum of incoming widths must equal (S). The final equation is linear in (S). When it selects a single value, the code tests that exact value regardless of its size. When it is an identity, positive and strictly ordered integral levels, positive labels, and pairwise distinct labels are still required. Level and label inequalities give an integral range for (S). Equal affine label functions discard a candidate. An unbounded range must contain a residue modulo (D) on which all heights are integral. Any system surviving with an unbounded integral parameter is returned explicitly, and the global census marks that order incomplete.

Two parallel edges have opposite signs because their heights agree. If an interior level has exactly one incident tile on each side, those two widths agree. Distinct tiles with equal widths must have opposite signs. The same reasoning applies to different tiles that uniquely occupy the bottom and top boundaries.

For each remaining integral vertical schedule, the coordinate solver chooses the leftmost cell of the lowest skyline. Any valid completion must place a tile there whose lower edge is at that height. The solver tests every piece with the required starting level that fits that horizontal skyline segment, memoizing only failed exact skyline states. Reaching a full schedule yields coordinates. Every recorded board was separately marked cell by cell to verify its inventory, tile shapes, disjointness, bounds, and full area.

The inventory classifier can be reproduced with, for example,

```sh
node raw_oblong_level_graphs.mjs 9 all order-9.json
```

For an independent finite cross-check, substituting a maximum label for `all` recovers the older C++ inventories for up to eight tiles through labels 32 and 38 and up to nine tiles through label 28. Exact comparisons and positive coordinates are in the adjacent JSON receipts.
