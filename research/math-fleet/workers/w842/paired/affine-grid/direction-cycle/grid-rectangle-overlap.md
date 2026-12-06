# Intersections of two small grids on four affine directions

Let F be a field of characteristic different from two and three. An affine grid is specified by a pair of independent linear coordinate functionals and a set of allowed values for each coordinate. Translations of the coordinate values are permitted. Suppose two grids use four distinct directions of coordinate lines, and each grid is of size at most 2 by 4 or at most 3 by 3, with either orientation allowed. Their intersection contains at most five points.

This bound concerns the whole grids, including a possible ninth point in either 3-by-3 grid. In particular two eight-point layer supports of endpoint cost six cannot lie in a common set of ten labels. They would share at least six labels.

## Proof

Suppose six common points have been chosen. If both grids have a side with only two coordinate values, their two lines in that direction meet the two corresponding lines of the other grid in at most four points, since the directions are different.

Now suppose one grid has a two-line side and the other has both coordinate ranges of size at most three. Each of the latter grid's coordinate functionals is injective on each of the two lines, which have a different direction from its kernel. Hence each line contains exactly three of the chosen points. In either of the new coordinates the triples have the same set of three values. Their vector sums are therefore equal. Applying the old transverse coordinate gives 3a=3b for the two distinct line values a and b. This is impossible in the stated characteristic.

It remains to consider two 3-by-3 grids. If a row of either grid holds three chosen points, take it as the old row y=0 by translating the origin, and let X be its three x-values. All six points have old x-coordinate in X. After subtracting constants and rescaling, the two new coordinates have the forms x+ay and x+by, for distinct nonzero a and b. Each of these coordinates already takes all three values of X on the old row, so it takes values in X throughout the six points. At a point with y nonzero, the three values x, x+ay and x+by are distinct. They exhaust X and give
\[
  3x+(a+b)y = \sum_{z\in X} z .
\]
For any fixed nonzero y there is at most one such x. There are only two further rows. This accounts for at most five points. The same argument works for either coordinate and either grid.

Otherwise, in each of the four coordinates the six points form exactly three pairs of equal value. In the first grid, the six points are the six edges of the simple bipartite incidence graph on the three rows and three columns. Every vertex has degree two. This graph is a six-cycle, since every component is a cycle of length at least four.

Partition the six points alternately around that cycle into triples P and Q. Each triple uses every row and column once, so their vector sums are equal. In one of the new coordinates, if its three equal-value pairs have only one pair between P and Q, write u for the value of the crossing pair, v for the value of the pair inside P, and w for the value of the pair inside Q. The equality of sums gives u+2v=u+2w. This contradicts the distinctness of v and w in characteristic different from two. The number of crossing pairs is odd, so all three pairs cross.

Six of the nine possible pairs between P and Q already lie on the consecutive edges of the old cycle, and cannot repeat under a different coordinate direction. The only possible new equal-value pairing consists of the three remaining antipodal pairs. Both new coordinate directions would therefore assign the same coordinates to each antipodal pair, although the points are distinct. This is impossible.

## Sharpness and independent verification

The five points (0,0), (1,0), (−1,0), (0,1), (0,−1) belong to 3-by-3 grids in the coordinates (x,y) and (x+y,x−y). Their four directions are distinct over every field in the statement. This attains the bound.

The fixed prime-field construction pairs consecutive slopes and pairs its final slope with the vertical direction. Run `node verify-grid-overlap.mjs` to repeat the finite check for F5, F7 and F11. The program fixes an old coordinate in each direction to zero by translation and one old gap to one by common scaling. These operations preserve every layer direction. It tries both orientations of a 2-by-4 grid and all normalized 3-by-3 grids, including all nine points. For every choice of six old points it tests the exact coordinate range sizes in every different layer. It also returns actual five-point witnesses. The recorded JSON came from executing the source in V8. The proof itself does not use the finite calculation.

This lemma eliminates the three 8-cell, 6-endpoint footprint on ten labels under the four-direction hypothesis. The remaining parts of a full coloring result require their own bounds.
