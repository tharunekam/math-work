# A forced leftward displacement in the N52 complement

For any exact tiling of the side-198 inventory in `source/n52-best103.txt`, at least one tile must start 41 or more columns to the left of its recorded coordinate. Tiles may move any distance to the right or vertically. Every tile may rotate.

Suppose instead that the recorded horizontal start of each tile is at most 40 more than its new start. Only labels 31, 34, 40, 41, 42, and 43 can start at the left edge. Their heights have to sum to 198. Among those six labels the only possible boundary inventory is 31, 40, 41, 42, 43. Their smaller dimensions total 197, so precisely one of those five tiles uses its larger dimension as its height. The accompanying table checks all 729 choices of absence or orientation and lists the five solutions.

The first vertical edge to end is the right edge of tile 31. Its coordinate and outgoing height are either (31, 32) or (32, 31). Until that edge, the left-hand tiles already occupy every row. Thus each replacement tile must actually start at that edge.

At either coordinate, the remaining possible incoming labels are 19, 22, 26, 27, 34, 35, 44, 46 and 51. Every incoming height is at least 19. Two tiles therefore contribute at least 38, and a single tile from this list has neither height 31 nor height 32. The required cross-section cannot be filled.

The argument constrains only the recorded horizontal starts. The coordinate search and the remaining open partition question use the same physical inventory. The Lean statements for this argument are in `ColumnFlow.lean`, `FirstBoundary.lean` and `N52LeftBoundary.lean`.
