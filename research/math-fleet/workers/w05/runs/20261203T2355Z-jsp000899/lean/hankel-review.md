# Independent statement and source review

The checked [Lean source](HankelPatterns.lean) has SHA-256 bd6390cf7dfcf32879d9fd61e4ae605d6a0cc4d929917bdb82f2e7c8ff74b84b, matching the [checker receipt](hankel-checker-receipt.json). The three reported declarations implement the nine-site planar obstruction in the [ordinary proof](../theory/hereditary-four-site.md).

- The variables are actual sites in real Euclidean two-space. The rank bound holds for arbitrary sites, with no injectivity hypothesis. After relabeling the matrix rows and columns from zero-based offsets to $1,\ldots,7$, its entries are $\|p_i-p_j\|^2-\|p_{i+1}-p_{j-1}\|^2$. The six factor columns encode the two norm differences and the two pairs of coordinate products. Their product has rank at most six.
- The second declaration assumes the nine points are distinct and imposes the nested distance equality only at $1\le j<i\le7$. The diagonal entries are negative squared distances between the distinct sites with indices two apart. Triangularity and those nonzero entries imply rank seven, a contradiction.
- The last declaration compares arbitrary pairs of distinct sites with the same ordinary integer sum of indices. Taking the two pairs at a nested position gives the preceding hypothesis. No assumption is made about distances for different sums.
- The receipt records a successful warning-as-error check under Lean 4.33.1 and only propext, Classical.choice and Quot.sound for all three declarations. I compared the source semantics and digest to that receipt without rerunning its kernel check.

This formally proves the nine-site obstruction. The unrestricted prize problem and the separate sharper eight-site ordinary proof have different statements.
