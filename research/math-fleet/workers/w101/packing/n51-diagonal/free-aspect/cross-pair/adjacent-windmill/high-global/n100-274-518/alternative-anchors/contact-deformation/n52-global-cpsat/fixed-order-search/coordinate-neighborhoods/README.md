# Origin neighborhoods for the 198-square inventories

For all twelve recorded side-198 inventories, every full packing with the same labels must move at least one tile's lower-left corner farther than the corresponding radius in the table. Distances are measured in the maximum norm against the original labeled hints in the frozen 6,960,000-node checkpoint. All tiles may move at once and rotate independently, and every pair may separate in any of the four directions.

| Inventory | Largest radius excluded in this run | First radius left open |
| --- | ---: | ---: |
| 0 | 39 | 40 |
| 1 | 44 | 45 |
| 2 | 38 | 39 |
| 3 | 38 | 39 |
| 4 | 38 | 39 |
| 5 | 44 | 45 |
| 6 | 45 | 46 |
| 7 | 41 | 42 |
| 8 | 39 | 40 |
| 9 | 44 | 45 |
| 10 | 44 | 45 |
| 11 | 40 | 41 |

Each tile has four finite origin sets, one for each coordinate and rotation. An orientation requires both of its sets to be nonempty. In a fixed orientation, a tile at a specified coordinate must have at least one nonoverlapping relative placement with each other tile. One such separating direction suffices. Removing a coordinate with no support for a given pair preserves every physical solution.

At every integer line of a complete square the cross-sectional lengths of the tiles sum to the side of the square. A tile contributes zero or its transverse dimension. An origin is removed when its contribution cannot combine with any choice from the other tiles to reach the target. Future eliminations use both the row and column projections, with orientations shared between them. An unresolved projection still requires an actual two-dimensional packing.

The traces contain every removed origin and a reason. The independent verifier reconstructs the original coordinate sets and checks the removals with ordinary finite sets and Boolean arrays. It verified 5883 revisions removing 27477 origins. The physical controls retained all 2,868 original tile placements in 132 perturbed neighborhoods of the 22 known positive squares.

The exact certificates concern the recorded labeled neighborhoods. The full MO314229 tiling remains open.

## Branching on the first surviving radii

Every branch partitions the remaining possibilities by a tile's full pose, its orientation, or its possible starts on one axis. Cell-by-cell reconstruction verifies each completed assignment. On all 37 unrestricted small inventories, the search reproduced the independent cell enumerator's result in 169 nodes, including both positive packings. It also reconstructed all 22 known side-102 placements from exact or perturbed origins.

At inventory 11, radius 41 exhausted in three nodes. At inventory 7, radius 42 exhausted in three nodes. Inventory 0, radius 40 exhausted in fourteen nodes. The nine other first-surviving neighborhoods have stored disjoint resume frontiers after 150 nodes apiece. The earlier coordinate-flow solver in `packing/n52-fusion/coordinate_flow.cjs` also uses strip sums and relative-position support and adds signed balances at coordinate edges. The present 12-inventory certificates include each individual deletion and its independent replay.

## Endpoint paths on each cross-section

A complete packing cuts every row and column into a path of adjacent intervals from 0 to 198. A possible segment gives a directed edge from its transverse origin to its endpoint. Only edges on a full path can occur. If all such paths use the same tile, that tile must cross the line. A tile forced to cross may only start at an origin supported by a full path. The temporary path graph permits repeated use of a tile, so an exclusion remains sound under the one-use rule.

Enable this refinement with `endpointPaths: true`. The solver computes unavoidable tile labels in one traversal. The independent verifier deletes each designated label and tests reachability again. It checked 9033 revisions and 26743 individual origin deletions. All 1,912 known tile placements survived across 88 perturbed physical controls.

| Inventory | Excluded radius with endpoint paths | First radius left open |
| --- | ---: | ---: |
| 0 | 42 | 43 |
| 1 | 49 | 50 |
| 2 | 39 | 40 |
| 3 | 39 | 40 |
| 4 | 39 | 40 |
| 5 | 49 | 50 |
| 6 | 49 | 50 |
| 7 | 42 | 43 |
| 8 | 49 | 50 |
| 9 | 49 | 50 |
| 10 | 49 | 50 |
| 11 | 50 | 51 |

For the 32-tile, 86-overlap inventory (11), every complete placement must move at least one original label's origin by 51 grid units in at least one direction. Both orientations were available for every label, with all relative orders free.

## Cell capacities and signed edge sums

Group the cells of the square by the set of tile labels that can cover them. Each group needs one unit of tile area for every cell, and each label supplies exactly its own area. A nonnegative integral flow must assign all the area. When the total flow is too small, the certificate identifies labels whose combined area is smaller than the number of cells forced to use those labels.

For a feasible total flow, a group can give an additional unit to a tile precisely when a return path exists in the residual network. The group-to-tile edges have capacity strictly greater than the square's area. Each already-used edge has a reverse residual arc. Thus the test identifies the whole set of possible tile labels for each group across all integral full flows. It is necessary for a physical packing. A candidate rectangle must lie inside that tile's supported cells and cover any cells whose sole supported label is that tile.

Signed edge balance uses the existing `n52-fusion/coordinate_flow.cjs` support routine. At an interior coordinate the total transverse length starting there equals the total transverse length ending there. At the two walls the signed differences are the side and its negative. The independent trace checker enumerates attainable integer sums directly. Endpoint-graph caching reuses a result only when the transverse origin sets and both masks of eligible tile orientations agree.

The residual-flow implementation matched all 2,780 complete assignments in 1,300 exhaustive small controls. The physical controls preserved all 2,868 recorded tile poses in 132 neighborhoods. Independent conditioning checked 66, 74, and 67 single-group flows in three geometric fixtures that admit an area allocation but cannot contain the indicated whole rectangle.
