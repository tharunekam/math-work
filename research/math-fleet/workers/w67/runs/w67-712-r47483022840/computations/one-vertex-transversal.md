# Exact one-vertex recurrence for clique-free hypergraphs

Fix integers 0 ≤ r ≤ k and an old (r+1)-uniform family F on n labelled vertices avoiding the complete (k+1)-vertex family. Let t(F) be the fewest r-sets needed to hit every k-set whose (r+1)-subsets all lie in F. To hit such a k-set means that it contains at least one of the chosen r-sets.

Then the maximum size of a clique-free (r+1)-family on n+1 vertices equals the maximum over all such F of |F| + binom(n,r) − t(F).

For the upper bound, delete one vertex. Every old k-clique must contain a missing r-set of the deleted vertex’s link. For the lower bound, add to F exactly those new edges whose r old vertices avoid membership in a minimum hitting family. This blocks every clique through the new vertex and attains equality.

The comparison proof includes the old-core/link reconstruction, the finite maximum over every possible old family, and finite vertex renaming to the exact Hypergraph.cliqueExtremalNumber definition used upstream. Modules CliqueSections, ApexTransversal, ApexReconstruction, and LabelledApexRecurrence have 29 exported theorems in total. Each comparison compilation used Lean 4.36.0 and printed the dependencies of every export. The native verification request pins the exact sources and upstream Lean 4.33.1 target. The asymptotic density remains undetermined.
