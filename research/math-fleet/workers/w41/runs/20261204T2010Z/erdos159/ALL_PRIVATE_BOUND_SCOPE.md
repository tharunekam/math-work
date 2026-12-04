# The explicit all-roots-private theorem

The main statement assumes a finite ambient vertex type, common-neighbor
uniqueness, a maximum independent set `I`, a function `p : V -> V`, and

`forall v in I, PrivateNeighbor G I v (p v)`.

It concludes `(Fintype.card V)^2 <= 16 * I.card^3`. The proof composes the
already separate linear cover `N <= 3*a + e`, the actual representative graph
edge budget `e^2 <= a^3`, and the arithmetic lemma translating these bounds.
It introduces no assumed graph estimate and does not remove the private
representative hypothesis.

The convenience version replaces the specified function by the exact
existence hypothesis `forall v in I, exists x, PrivateNeighbor G I v x`.
Classical choice chooses such an `x` on `I`; outside `I` the selector sends
each vertex to itself. Consequently the construction needs no nonempty
ambient-type assumption and also handles the empty graph.

The guard repeats both complete signatures and also tests the existential
version with `CommonNeighborUnique` and `PrivateNeighbor` expanded. These
files begin as uncompiled drafts until a pinned remote receipt verifies them.
The theorem is restricted to the stated class and does not prove the general
Erdos 159 statement; an arbitrary maximum independent set need not have a
private neighbor at every root.
