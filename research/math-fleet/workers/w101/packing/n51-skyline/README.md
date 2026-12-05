# N = 51, square sides 126 and 176

This search uses all individual rectangles k by k+1 for k = 1 through 51. Their total area is 46,852, exactly 126² + 176². The finite target is the positive leaf mo-314229.R1.H2. A packing in these boxes would prove that leaf.

For each square, store the occupied height of each column. At its lowest height, the leftmost cell of a maximal vacant run must be filled by a rectangle starting at that cell. All columns have at least that height, so its bottom edge rests at that level throughout its width. Choose the narrowest such run across both squares. A vacant interval of width below 64 on that line must be a subset sum of remaining widths, with either orientation. A vertical distance to the top at every column similarly must be a sum of remaining heights. This pruning uses distinct remaining tiles. The distance checks have no effect at 64 or more.

Independent reflections and transposition of each square allow the largest corner tile to occupy the lower left, with its longer side horizontal. Every exact solution therefore occurs with one of the 51 first-corner labels in the 126-square. A bounded run produces either integer coordinates, a complete exhaustion of its fixed-corner case, or a restart path. The path names the first unvisited node in the deterministic depth-first search. It is specific to the source revision, box dimensions and first corner.

The seven-tile side-16 example from the original MathOverflow discussion is checked before the numerical search. A separate verifier checks every placement, boundary, pairwise separation, tile identity and area for any candidate returned.
