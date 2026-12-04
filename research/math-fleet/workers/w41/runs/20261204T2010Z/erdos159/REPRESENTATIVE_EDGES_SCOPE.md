# The quantitative private-representative budget

The new graph has vertex type `{v // v ∈ J}` and adjacency
`G.Adj (p v) (p w)`. It is a genuine `SimpleGraph` obtained by `comap`.
Its edge count is proved equal to `representativeEdgePairs.card` by mapping
each unordered pair of subtype vertices to its literal two-element root
finset. The map is injective and its image is exactly the charging edge
family. This equality needs neither C4-freeness nor private representatives.

For private representatives, the previously proved injection on `J` makes
the comap C4-free whenever `G` is C4-free. Applying the independent edge
estimate to this finite graph proves

`representativeEdgePairs.card ^ 2 <= J.card ^ 3`.

Combining that result with the finite charge budget, and bounding singleton
private roots by `J.card`, gives

`(Q.card - J.card) ^ 2 <= J.card ^ 3`.

This is natural-number subtraction. When `Q.card <= J.card` the left side is
zero; otherwise it is the squared excess above the root count. The hypotheses
continue to require that every member of `Q` has at least two neighbors in
the maximum independent set `I`, that its entire `I`-trace lies inside `J`,
and that every root in `J` has a chosen private representative. Thus this is
a bound for the positive-private portion; it places no constraint on vertices
whose trace includes a zero-private root.

These files initially remain uncompiled drafts until the pinned remote runner
returns a clean receipt. The proof contains no placeholders or assumed
extremal estimates, and does not prove the full Erdos 159 Ramsey statement.
