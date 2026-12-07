# Three fixed oblongs force the unit domino twice

In the 198-square placement, consider the three tiles 45, 47 and 49 at their recorded origins and orientations. Their rectangles in half-open coordinates are [105,150) × [0,46), [150,198) × [0,47), and [149,198) × [47,97).

The cell (149,46) has its upper and lower neighbours occupied. Its covering oblong has height one. The only such oblong is label 1 oriented horizontally. Its right neighbour is occupied too, so that domino also covers (148,46).

The tile covering (147,46) has its upper and right neighbours occupied. Its height is at least two, so it covers (147,47), and its right edge is at 148. Consequently (148,47) has occupied neighbours to its left and right, belonging to tiles that cannot cover it. A covering tile must have width one, but label 1 has already been placed horizontally in row 46.

This uses only positivity and uniqueness of the oblong labels. It excludes the three prescribed placements for arbitrary remaining tiles and orientations. The attached finite coordinate certificate independently checks the stated 32-label inventory using only elementary rectangle containment and separation.
