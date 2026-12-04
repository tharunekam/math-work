# Every opposite-color witness sparsification matches global maximizers

Let `H` be a global maximum-cardinality C4-free cube subgraph, and let
`K` be **any** C4-free subgraph of the same cube. Color `R=H\K` red and
`B=K\H` blue. Every square completely contained in `H union K` has at
least one red and at least one blue edge, since neither graph contains a
full square. Independently in each such square, choose just one red and
one blue edge, arbitrarily. Join the chosen pair in a bipartite witness
graph `J` on `R,B`. The pair can consist of adjacent or parallel edges.

**Claim. Every such sparsification admits a matching covering all blue
edges.** For any `U subset B`, form `H'=(H minus N_J(U)) union U`.
A full square in `H'` would lie in `H union K`. All its blue-only edges
would have to belong to `U`, since no other blue-only edge was added.
In particular, its chosen blue witness belongs to `U`, so its chosen red
neighbor was removed from `H'`, a contradiction. Global optimality now
gives `|H'|=|H|-|N_J(U)|+|U|<=|H|`. This is Hall's condition.

If `K` is also globally maximum, `|B|=|R|`, and the matching is perfect.
Every connected component of **every** chosen witness graph therefore
has equally many red and blue edges-as-vertices. One may interchange
the red and blue labels on any collection of whole components: each
covered square keeps its chosen opposite-color pair, so neither output
contains a full square. The total edge count remains `2 ex` and thus
both outputs are again global maximizers. If both starting graphs also
minimize degree energy among maximizers, the total energy of the two
outputs cannot decrease.

For a fixed `U`, the potentially newly full squares are exactly the
covered squares all of whose blue-only edges belong to `U`. In each such
square, deleting at least one red-only edge suffices. A sparsification
can choose its blue witness outside `U` on every other square, and can
choose on the dangerous squares any red hitting set. Thus minimizing
`|N_J(U)|` over all witness choices recovers precisely the size of a
minimum red hitting set for those squares. The Hall formulation is an
exact family of exchange constraints rather than an extra hypothesis.

**What is equivalent, and what is new as a usable interface.** If a
C4-free `H` admits the asserted blue-covering matchings for all C4-free
`K` (even for one sparsification per `K`), then `|K\H|<=|H\K|` for
each `K`; hence `H` is globally maximum. Conversely global maximality
gives the stronger every-sparsification assertion just proved. Merely
restating that universal equivalence does not bound `ex`. Its structural
content for a *chosen* comparator is that the matching must route through
actual cube squares even after independently discarding all but one
opposite-color pair in every covered square. In particular, no square
empty in `H` can serve as a witness, since that would require `K` to
contain all four of its edges.

For two maxima, extend a perfect matching to a bijection of edge sets
by fixing common edges. The endpoints of each pair of matched edges
within a square can be bijected with displacement at most one in cube
distance. Thus the incidence measure `d_H(v)` transports to `d_K(v)`
in one cube step. Taking `K` to be a uniformly random cube translate
and averaging gives a coupling to the uniform measure of the same
total mass, still of displacement at most one. On a face with axes
`i,j`, the difference between the two matched edge-incidence sums
has zero Fourier coefficient at every Walsh set that contains either
both or neither of `i,j`; only sets separating the two axes contribute.
These facts follow directly from the adjacent- and parallel-edge cases.

Nothing here proves a subquadratic bound on total forced pressure,
controls the middle Fourier orders of the degree, or proves asymptotic
density one half. A usable quantitative argument still has to choose
comparators and square witnesses for which this matching requirement
imposes a stronger aggregate constraint than the edge-count comparison
alone. No Lean verification or unrestricted Erdős 86 claim is made.
