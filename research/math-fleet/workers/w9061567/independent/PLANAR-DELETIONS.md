# Three planar configurations cover every deletion of the H3 leaf

Three configurations of fifteen points in the ordinary Euclidean plane give counterexamples after every possible deletion of one of the sixteen H3 labels. Three is the smallest number of ordered configurations that can cover all sixteen deletions. The points all have the form `(i,y[i])`, with equally spaced x-coordinates `i=0,...,14`.

| Row | Deleted original label that this row covers | Heights in increasing x-order |
| --- | --- | --- |
| A | 0 through 6 | `-21, -9, -9, -10, -12, 22, 18, 15, 13, -1, -4, -8, -8, -12, -15` |
| B | 7 through 9 | `25, 25, 26, 28, -27, -17, -6, -2, 8, 17, 4, 1, 15, 20, 24` |
| C | 8 and 10 through 15 | `4, 5, 5, 9, 9, 10, 25, 27, 30, 34, 4, -27, -34, 6, 6` |

After a deletion `d`, identify the remaining fifteen labels with their increasing ranks. Every pin containing `d` disappears. All other pins transfer by the map `i ↦ i` for `i<d` and `i ↦ i−1` for `i>d`. In particular, `d=0,1,14,15` remove none of the eight original pins. A row works unchanged for every deletion in its column.

For an increasing triple, assign true exactly when its signed area determinant is positive. Each configuration has no three collinear points. Each satisfies all the four-point packet conditions, contains a false monochromatic five-set, and has no true monochromatic five-set. None contains a convex hexagon. This last fact rules out a false monochromatic six-set. It also rules out both H3 conclusions: a true chain is strictly convex upwards and lies below the segment joining its endpoints, while a false chain is strictly concave and lies above it. The two chains have no common interior vertex and together trace the boundary of a strictly convex polygon. The two requested chain-length pairs, (4,4) and (5,3), each give six vertices after counting each endpoint once.

The verifier enumerates all 5,005 six-point subsets in each row. Its convex-hull statistics and one false monochromatic five-set are below. All indices in this table are ranks on fifteen points.

| Row | False monochromatic five-set | Triangular hull | Four hull vertices | Five hull vertices | Six hull vertices |
| --- | --- | ---: | ---: | ---: | ---: |
| A | 0, 1, 2, 3, 4 | 703 | 2937 | 1365 | 0 |
| B | 4, 5, 7, 10, 11 | 579 | 2886 | 1540 | 0 |
| C | 0, 1, 2, 10, 11 | 667 | 2880 | 1458 | 0 |

## Why three configurations are necessary

The surviving pins of deletions 0, 7 and 10 are pairwise incompatible on the same fifteen ordered ranks. For deletion 0, the fixed false sign on original `(5,6,7)` becomes a false sign on rank triple `(4,5,6)`. For either deletion 7 or deletion 10, the original true pin on `(4,5,6)` survives unchanged. To distinguish deletions 7 and 10, deletion 7 transports the false pin on original `(8,9,10)` to `(7,8,9)`, and deletion 10 leaves the true pin on original `(7,8,9)` in place. This forces at least three different sign assignments, even among abstract packet colourings.

These constructions certify the lower side of the sixteen-point bound for this leaf. Relabelling a row creates the corresponding fifteen-point counterexample. Extending such a counterexample to sixteen points while keeping the remaining H3 conditions and avoiding the two conclusions is impossible by the sixteen-point theorem. No claim about the number of all fifteen-point counterexamples is required.

## Reproduction

Run `node verify-planar-deletions.mjs` from this directory. The checker uses integer arithmetic and JavaScript built-ins. It enumerates ordered triples and packets, checks the five-vertex colour conditions, calculates every six-subset's hull by the monotone-chain algorithm, checks all surviving pins for each omitted label, and verifies the three pairwise pin conflicts.
