# Scope of the finite graph edge budget

This auxiliary module proves an estimate for the actual Mathlib
`SimpleGraph.edgeFinset`, rather than accepting an edge estimate as a premise.
It assumes only a finite vertex type, decidable adjacency, and the absence of
`(cycleGraph 4).IsContained G` in its final theorem. Decidable adjacency is a
computational typeclass, available classically for every simple graph.

The exact intermediate counting statement is

`sum_v choose(degree(v), 2) <= choose(Fintype.card V, 2)`.

For different vertices, their families of unordered neighbor pairs are
disjoint: any common pair would violate the checked common-neighbor uniqueness
bridge. Their union lies inside the unordered pairs of all vertices. This
counts the pair budget without an unproved extremal estimate.

The proof then sums `d^2 = 2 * choose(d, 2) + d`, uses the elementary degree
bound, applies natural-number Cauchy--Schwarz, and substitutes Mathlib's exact
handshake identity `sum_v degree(v) = 2 * edgeFinset.card`. The deliberately
coarse result is `edgeFinset.card^2 <= (Fintype.card V)^3`. It also covers empty
vertex types without dividing by the vertex count.

The source contains no unfinished proof placeholders. Its initial status is an
uncompiled draft until the pinned remote checker supplies an actual receipt.
This estimate is a standard auxiliary fact and does not establish any new
Ramsey exponent or the full Erdos 159 statement. It uses no private-fiber or
exchange assumptions and is independent of the pending charging modules.
