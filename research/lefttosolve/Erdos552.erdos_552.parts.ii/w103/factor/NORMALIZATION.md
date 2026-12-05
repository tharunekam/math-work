# Restoring a deleted token in the full matching gadget

A port has exactly one possible external partner, given by an involution, and is adjacent to each dummy at its own original vertex. A dummy is adjacent only to ports at its original vertex. The residual graph is the induced relation on the subtype of surviving tokens.

Starting with any set of surviving tokens, classify each original vertex by the existence of a surviving port and a surviving dummy. The normalized graph retains a vertex's ports unless it belongs to S, and retains its dummies unless it belongs to T. The initial set is contained in the normalized set. At every intermediate set between them, each newly allowed token has surviving neighbors in at most two connected components.

- At an S vertex every port remains deleted, so a restored dummy has no neighbors.
- At a T vertex all dummies remain deleted, so a restored port has only its external counterpart as a possible neighbor.
- At a U vertex choose a port and a dummy that were both present initially. For a newly restored dummy, every adjacent port reaches the chosen port through the chosen dummy. For a newly restored port, every adjacent dummy reaches the chosen dummy through the chosen port. Its external counterpart contributes at most one further component.

These representatives are actual neighbors of the restored token. The walks through the chosen port and dummy classify all vertices reachable from any neighbor. The conclusion holds for every restoration order that stays within the normalized set.

The option-type description of adding one vertex maps the new vertex to the restored token and each old vertex to itself. The map is onto the new induced residual graph. It is injective when the token was deleted, and it preserves and reflects adjacency. This connects the finite-component restoration result to the actual half-edge gadget.

The normalized residual contains isolated dummies at S vertices, isolated T ports whose counterpart belongs to S, two-token components from T--T edges, and components meeting U. For the last type, each T--U edge adds one pendant token to its U cloud. The U-component population parity was checked separately in CoreParity.lean.
