# General neighborhood/trace coupling

Let `I` and `B` be finite vertex sets, and let `v` be a vertex outside `I`.
Assume that every member of `B` is adjacent to `v` and that distinct vertices
have at most one common neighbor. Then the finite traces
`neighborsInFinset G I w`, for `w` in `B`, are pairwise disjoint.

Indeed, an anchor `a` in two different traces would make the corresponding
two members of `B` common neighbors of both `v` and `a`. The condition
`v` outside `I` ensures `v` and `a` are distinct. Common-neighbor uniqueness
therefore identifies those two members of `B`, contradicting distinctness.

The disjoint union of traces is contained in `I`, so their cardinalities sum
to at most `I.card`. If each trace has cardinality at least a natural number
`r`, this gives `r * B.card <= I.card`. A wrapper states this result using
Mathlib's actual `(cycleGraph 4).IsContained G` exclusion.

No maximum independent set, independence, disjointness between `I` and `B`,
finite ambient type, or positive lower bound on `r` is assumed. Empty sets
and `r = 0` are included. The condition `v` outside `I` remains explicit;
without it, distinct traces may all contain `v`.

The source and full-signature guard begin as uncompiled drafts until the
pinned remote checker returns an actual receipt. This is a general coupling
fact for the unresolved obstruction, not a proof of the Erdos 159 root.
