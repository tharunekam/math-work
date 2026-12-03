# Independent quadrant-oracle review

**PASS**, scoped to `quadrant_oracle.py` SHA-256
`75272165c207bdb4e77f2b37658b0409b0a000236dd29efdc654f5308e9ca704`.
This review constructed no SAT solver and ran no SAT search. It rebuilt the
finite CNFs, reconstructed geometry independently, and inspected the saved
positive/negative control evidence. The machine-readable receipt is
`verification/quadrant-oracle-independent-review.json`.

## Geometry and shared identifiers

The master retains all 756 complete V placements meeting the central cross.
Each quadrant has exactly 252 relevant shared placements and 900 internal
placements. These disjoint classes cover all 1,152 legal placements meeting
that quadrant. The review reconstructed every physical clause: each cell has
one positive tile-or-hole coverage clause and every negative pair, enforcing
exactly one covering item.

Shared placement IDs are the original master's IDs, and pattern flags keep
their original master IDs. All local tile, hole, and sequential-counter
variables lie above the master's maximum ID, 11,258. Local IDs intentionally
repeat across the four separate solvers; they are existentially quantified
separately and must not be merged as one Boolean assignment.

## Pattern selection and core clauses

The OR of 658 flags plus the sequential at-most-one clauses enforces exactly
one pattern. Each selected flag implies every listed hole, while each hole
implies the OR of flags listing it. With exactly one flag selected, the hole
set therefore equals that pattern, including absence of all other holes.

An oracle query fixes the selected flag and both truth values for every
relevant interface placement: 253 distinct assumption literals. If its local
CNF `Fq` is inconsistent with a core `C` of those assumptions, then `Fq`
implies the disjunction of the negations of the literals in `C`. Every full
packing extending the master provides a model of `Fq`, so that disjunction
is a necessary master clause. The implementation preserves negative
assumptions correctly: absence of a tile can yield a positive tile literal
in the learned clause. No private variable can enter the extracted core.

## Composition

All four successful queries must use **the same complete, checked master
assignment**. Include its interface tiles once, then add the geometric tile
lists from the four local models. Internal tiles stay in disjoint quadrants;
each local exact cover prevents overlap with every selected interface tile
touching that quadrant. The master's clauses already prevent overlap between
complete interface footprints.

The four quadrants contribute `4*(289-3)` covered cells and the central cross
contributes `69-3`, totaling 1,210 cells. Pairwise disjoint five-cell tiles
therefore give exactly 242 placements and fifteen holes. The four published
positive controls use different local assignments and are not themselves
such a combined packing.

## Controls and limits

The master hash and all four oracle CNF hashes exactly match the saved
receipt. All four positive geometries were independently reconstructed,
including the corrected conversion from source `(x,y,horizontal_sign,
vertical_sign)` to `(row=y,column=x)`. All four negative cores have the
correct assumption scope and negated clauses; their saved independent
MiniSat replays report UNSAT, with core lengths 8, 7, 25, and 12.

No soundness issue was found. One operational issue remains for integration:
`independent_core_check` calls an unbounded `solve()`, so arbitrary future
hard-core replays need an external bound or a limited solve. Independent
solver agreement is computational evidence, not a Lean certificate. This
review also does not establish the catalog's completeness, coverage of other
hole-budget cases, or a full-root result.
