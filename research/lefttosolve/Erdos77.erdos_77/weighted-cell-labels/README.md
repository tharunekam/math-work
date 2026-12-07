# Weighted cell and edge bounds for Ramsey grid constructions

Let $G,H$ be red–blue colorings on $N$ vertices in which neither color contains a $k$-clique. On the product of the vertex sets, use the old colors along rows and columns. A Boolean table assigns the color of a crossing edge from its two seed colors. Allow the resulting product coloring to change on any set of unordered edges.

For $k\ge 2^{26}$ and $N\ge 2^{\lfloor(k-6)/2\rfloor}$, let $D$ be any simple graph containing all changed edges. If the product coloring avoids a monochromatic clique of order $2k$, then

$$
2^{\lfloor k/191\rfloor} N^2 < 2|E$D$| + N^2 .
$$

Thus the required average number of incident edits on the product grid exceeds $2^{\lfloor k/191\rfloor}-1$. The argument applies to every one of the 16 Boolean tables. The exact declaration is `Erdos77WeightedCells.disagreement_edges_lower_bound` in [RamseyWeightedEdgeCost.lean](lean/RamseyWeightedEdgeCost.lean).

The weighted counting argument first proves that a single cell-label class of density at least $2^{-\lfloor k/191\rfloor}$, on which all edges obey the prescribed rule, contains a monochromatic $2k$-clique. Edges outside the class may be arbitrary. Applying this to a maximum independent set of $D$ and using the finite independence-number bound gives the displayed inequality. The module [RamseyWeightedNoise.lean](lean/RamseyWeightedNoise.lean) also proves that more than $2^{\lfloor k/191\rfloor}$ labels must actually occur for its stated $k\ge 2^{40}$ version. The construction obstruction leaves Erdős problem 77 open.

## Verification

Ten Lean modules extend 28 byte-identical inputs already published in the [critical-cell-label packet](../critical-cell-labels). [The source map](source-paths.json) locates all 38 inputs. [The source manifest](evidence/sources.json) gives their original Git blobs, SHA-256 digests, import order and audit names. The workflow verifies these digests, restores the pinned Mathlib cache, builds the exact Formal Conjectures Ramsey import and compiles each module with warnings treated as errors.

The [original Windows run](https://github.com/tharunekam/math-work/actions/runs/47718715193/job/146301028748) exited successfully on Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Its [receipt](evidence/receipt.json) records each exact command, all 38 exits, compiled-object digests and the 133 named axiom audits. The original archive SHA-256 is `a11e3f03bdd58a7377bddf12effb05587dab0b3cc9bc75017fc649a35774af65`. [Verification provenance](evidence/origin.json) and [raw compiler logs](evidence/logs) accompany the receipt.
