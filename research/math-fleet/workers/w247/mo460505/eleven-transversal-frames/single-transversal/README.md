# Complete numerical search with one invariant C11 spread

For an order-eleven action on a 2-(66,6,1) design, [at most one](../AT-MOST-ONE-SPREAD.md) of the thirteen full block orbits can be a parallel class. Assume one exists. Its representative meets every point orbit in one point. Remove it and write the remaining column multiplicities as a six-by-twelve layer-by-block matrix. The row sums are twelve, their pairwise scalar products are ten, and every column sums to six. Within a point layer there are exactly five undirected difference classes. Therefore each row is either type A, with five doubles and two remaining singles, or type B, with one triple, two doubles and five remaining singles.

Enforcing all these integer conditions gives 1,825 canonical matrices before excluding additional transversals. Exactly 1,673 have just the one specified transversal. They are distributed as follows.

| Number of type-A layers | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Matrices with exactly one transversal | 565 | 399 | 342 | 230 | 110 | 21 | 6 |

The checker appends rows of allowed multiplicities. Within identical previous column prefixes it lists new entries in increasing order. After each row it checks that the current row order gives the lexicographically least row-major matrix under permutations of the rows chosen so far and sorting the columns by these rows. If a prefix admits a smaller order, every completion does as well, because later rows can only reorder columns with identical current prefixes. The last row is recovered from column sums. Thus no equivalence class is removed by the pruning. The separate two- and three-transversal, all-type-B calculations recover the prior results of 112 and 17 matrices.

Run `node matrices.mjs` for the complete one-transversal census, with no search limit. The four JSON files contain each class as six slash-separated rows. To proceed to coordinates retain those with no all-one column among the twelve remaining columns. The numerical matrices record necessary conditions. They do not provide a complete direction design.
