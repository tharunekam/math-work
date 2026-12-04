# A precise synchronous turn invariant

The three pair games have current active owners AB, AC, BC. Record each with a
Boolean indicating that its earlier-named owner is active. A node event shared
by two incident games is ready only if its owner is active in both projections.

The eight orientations have either one ready owner or form one of the two
directed 3-cycles. At a ready owner, cutting the edge to the later of the two
remaining owners before cutting the edge to the middle owner produces a cycle.
Cutting only the earlier edge, neither edge, or both edges preserves readiness.

`W19TurnScheduling.lean` states and proves the exact finite assertions by kernel
decision procedures, without native computation. Compilation and axiom receipts
must be attached before describing the file as verified.

This identifies a concrete proof obligation for the simultaneous game argument:
construct cut frontiers that avoid a forbidden single-edge switch while obeying
the two marked-tree prescriptions. Counting available successor labels alone
does not establish it.

The invariant is for synchronous events with both incident games unfinished.
An asynchronous proof may buffer a node or defer one label; such a proof instead
needs an explicit compatibility theorem for the deferred maximum, cardinality,
and history-dependent strategy reply. Neither the finite orientation result nor
a static schedule certificate establishes that stronger theorem.

The model must later be connected to Schipperus's exact game and its finished-pair
rules. It does not yet prove the three-summand ordinal partition relation.
