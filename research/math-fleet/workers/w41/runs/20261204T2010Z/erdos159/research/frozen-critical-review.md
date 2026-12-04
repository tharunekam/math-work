# Independent review of the frozen-set partial theorem

The root research lane and the independent claims-audit lane reviewed
`frozen-critical.md`, Sections 1–4. This is a mathematical review, not a
Lean receipt. The finite nonempty-edge hypothesis and bound alpha<=4 are
essential parts of the proved statement.

The critical cross-edge witness has equally many removed roots and other
inserted vertices. Frozen status and C4 pair uniqueness rule out witness
sizes zero, one, and two. At alpha four, equality forces the three pair
supports on the other roots. Witnesses at both endpoints of one pair force
all six pair vertices to exist; witnesses at both endpoints of every pair
then prohibit adjacency to all five others. This gives an independent
six-set, contradicting alpha four. The empty and edgeless cases are
correctly excluded rather than hidden by the vacuous criticality condition.

The conditional selective-subdivision argument also passes. Frozen status
supplies another selected neighbor w of the outside endpoint v. A critical
vw witness contains v,w and excludes u because uv would be a second edge.
Removing v gives a maximum set avoiding u,v; adding both new internal
vertices certifies criticality of the new middle edge when it is deleted.
The old uv witness handles the outer edges, and other old edge witnesses
extend by an internal vertex. Each subdivision raises alpha by exactly one
and preserves the displayed frozen maximum set. Iterating this construction
lengthens every cycle meeting the old anchor set, while the outside graph
is assumed C4-free. This is a conditional construction, not an example.

No unrestricted no-frozen theorem, connectedness of the single-swap graph,
positive private-root fraction, or Ramsey power improvement follows from
these arguments or the bounded checks. The note preserves those gaps.
