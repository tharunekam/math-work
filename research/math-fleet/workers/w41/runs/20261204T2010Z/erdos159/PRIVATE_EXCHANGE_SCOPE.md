# Private-neighbor replacement: exact hypotheses

`C4PrivateExchange.lean` is a research-helper draft. At creation it has not been
compiled. It does not claim any exponent improvement or solve Erdős 159.

The proposed replacement is

`J = {q} ∪ (I \ T) ∪ {p(v) : v ∈ T}`.

Here `I` is a maximum independent set, `T ⊆ I` contains every `I`-neighbor of
`q`, each `p(v)` is outside `I` and has exactly `v` as its `I`-neighbor, the
representatives are independent, and `q` is nonadjacent to every representative.

## Necessary distinctness condition

The general replacement theorem must also require `q ∉ T.image p`.
Nonadjacency does not imply distinctness in a loopless graph.

Without this condition, take `G = K₂`, `I = {v}`, its other vertex `q`,
`T = {v}`, and `p(v) = q`. All the other hypotheses hold, including nonempty
support and nonadjacency of `q` to every representative. The proposed replacement
still has one vertex, so it cannot contradict maximal cardinality.

Even `|T| ≥ 2` is insufficient when `T` merely contains the actual support:
two disjoint edges `a—q` and `b—r`, with `I = T = {a,b}`, `p(a)=q`, `p(b)=r`,
give the same obstruction.

For the intended multi-neighbor application, `q` has two **actual distinct**
neighbors `a,b ∈ I`. A private representative has only one `I`-neighbor, so
`q ≠ p(v)` for every `v`. The specialization
`maximum_private_exchange_two_neighbors` derives the missing condition from
these two neighbors.

The proof uses injectivity of private representatives, their disjointness from
`I`, and the exact finite-set identity `|I \ T| + |T| = |I|`. Thus the proposed
replacement has `|I|+1` vertices. No C4 assumption is needed for this exchange
fact; C4-freeness enters separate estimates of private-neighbor fibers.
