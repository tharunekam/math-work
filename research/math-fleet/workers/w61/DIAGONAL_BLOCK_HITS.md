# Countable diagonal block hitting for Erdős 592

The previous localized obstruction bounds the order type of the endpoints missing any one sufficiently large independent block. Finite intersections of its hitting conditions preserve full order type. For a prescribed countable sequence of such blocks, the new argument produces a single full subset of any full subreservoir on which every block is hit eventually. The cutoff may depend on the block.

## Diagonal construction

The proof reuses the verified W19DiagonalSuborders.diagonal lemma. In that lemma, write the countable well-order as an enumeration e. At stage n, remove the first n exceptional sets and the interval below the previous cut. Finite pruning preserves the full principal order type. Choose the next cut so that the surviving interval contains a block of order type at least the order type of the closed prefix through e(n). The union of these intervals is full by cofinality of those prefix types. For each i, all intervals after stage i avoid the ith exception, so its intersection with the union is bounded.

First use this construction on the nonneighbors of each independent block inside the localized reservoir. Then enumerate all vertices and apply it again to the intersections of their neighborhoods with the reservoir. Triangle-freeness makes these latter sets independent. The assumption excluding a full independent subset makes them small. The second thinning preserves every eventual hitting condition established by the first.

The result supplies a common full set of endpoints, with a varying witness allowed in each block. In particular, a fixed intermediate vertex cannot account for arbitrarily late hits on this set. An unrestricted Ramsey classification would still need an argument extracting the required homogeneous order type or constructing a countercoloring outside the positive cases.

The two new files import the prior W19PrincipalResidual and W19DiagonalSuborders dependency chains and audit the three new declarations. A passing compiler run and its printed axioms must be recorded separately.
