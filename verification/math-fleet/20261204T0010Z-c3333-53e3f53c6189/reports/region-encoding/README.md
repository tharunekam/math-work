# Physical packing to region exact-cover core CNF

`RegionEncoding35Review.lean` adds a generic semantic bridge from the official
`OMA.S_oeis_a214294.IsPacking` definition to actual `Std.Sat.CNF` evaluation.
It contains five theorem bodies and five corresponding `#print axioms` commands.
**The source is uncompiled. No Lean parser, elaborator or kernel has accepted it.**

The new source is isolated in this directory. It does not modify the source
worker's files or the separately frozen hosted-review packet.

## Concrete premise removed

Given an official physical packing, the final semantic theorem derives
evaluation of a region's exact-cover core CNF as `true`. It does not take core
CNF satisfaction, a compatible Boolean assignment, or an arbitrary claimed
hole set as a premise.

For a finite region `R`, packing `F`, indexed tile catalog and footprint map
`shape`, the physical assignment is defined by:

| Variable | Value is true exactly when |
|---|---|
| `place i` | `shape i ∈ ProjectionReview.project R F` |
| `hole p` | `p ∈ R ∩ Packing35.holes n F` |

Projection retains the whole footprint of every selected tile meeting `R`.
A tile crossing the region boundary remains represented by its complete five
cells. The region hole variables therefore describe the actual physical holes,
not holes created by clipping or discarding crossing tiles.

The module derives these three clause families:

| Clause family | Geometric validity condition | Clause |
|---|---|---|
| Coverage | `p ∈ R` | All catalog tile variables whose footprints contain `p`, followed by the positive hole variable for `p` |
| Tile collision | Distinct catalog indices with intersecting whole footprints | `¬place i ∨ ¬place j` |
| Tile–hole exclusion | A catalog tile contains region cell `p` | `¬place i ∨ ¬hole p` |

Coverage follows because a region cell is an actual hole or is covered by a
retained physical tile, which catalog completeness represents. Tile collisions
are excluded by physical pairwise disjointness and catalog injectivity.
Tile–hole exclusion follows directly from the definition of a physical hole.
Collision clauses may concern overlaps outside the region, because the
footprints and physical disjointness remain whole.

## The five declarations

All theorem names below are in `Packing35.RegionEncodingReview`.

| Theorem | Result |
|---|---|
| `project_tile_representable` | A retained physical tile has an index in a complete region catalog. |
| `hole_value_iff` | The physical hole valuation agrees with `ProjectionReview.regionHoles`. |
| `Primitive.physical` | Every geometrically valid region core clause evaluates to `true`. |
| `formula_physical` | Every list of valid region core clauses evaluates to `true` under the physical assignment. |
| `physical_not_unsat_relabel` | The corresponding numeric CNF cannot be UNSAT after an injective variable relabel. |

The formula theorem requires only that each listed primitive be valid. It does
not require every possible valid clause to occur: any valid subset is physically
sound. Conversely, it does not assert that every clause in an existing external
file is one of these primitives.

## Remaining explicit hypotheses

The semantic theorem has these premises:

1. `IsPacking n F`, using the official packing definition.
2. The finite region lies in `board n`.
3. `CatalogComplete n R catalog shape`: every legal physical placement meeting
   `R` occurs as a whole footprint at some listed catalog index. This is a tile
   enumeration obligation, not a hole-pattern catalog completeness claim.
4. `CatalogInjective catalog shape`: equal footprints at listed indices imply
   equal indices. This prevents selecting two distinct variables for one
   physical tile.
5. Each selected primitive clause has the stated geometric validity condition.

The numeric corollary also assumes an injective map from **all** region
variables, including both tile and hole variables, into natural-number IDs.
No concrete DIMACS numbering is asserted. Identifying a saved numeric clause
database with this generated formula remains a separate exact-data obligation.

These are geometric and enumeration conditions. There is no additional premise
that this physical assignment satisfies the core clauses; that fact is proved.
Catalog entries need not all be legal placements: completeness of legal entries
and injectivity are sufficient, since illegal entries cannot be selected by an
official packing.

## What is new relative to `Encoding35`

The existing `Packing35.Primitive.physical` is a whole-board result over the
fixed `Slot` universe for a 35 by 35 board, together with a fifteen-hole counter.
Its `slotsAt` and variable numbering are specific to that whole-board encoding.

This module instead permits any board size, any finite region and any indexed
catalog of complete physical footprints. It derives the local assignment using
`Projection35Review.project`, preserves crossing tiles, and relates hole values
to `R ∩ holes n F`. It exposes catalog completeness and both shape and numeric
injections where the saved quadrant encoding will need them. It has no hole
budget premise because these exact-cover core clauses do not need one.

`Encoding35` is imported for the established `Std.Sat.CNF` environment and its
relabel API. The new proofs do not invoke its whole-board physical clause or
formula theorem.

## Relation to the saved C3333 encoding

The frozen `quadrant_oracle.py` constructs one positive cell-cover clause and
all pairwise negative clauses among covering tiles and that cell's hole
variable. The three primitive families above provide the generic physical
semantics for that core construction. This source does not instantiate or
certify the script's finite placement enumeration, shared/private variable
renaming, or the exact saved CNF bytes.

The module also does not handle hole-pattern selectors, auxiliary counters,
budget constraints, strengthening clauses, component closure, catalog
classification, transpose normalization, symmetry transport or certificate
acceptance. Those require further witnesses and exact-data bridges. The full
C3333 physical-to-CNF bridge is still incomplete, and the full A214294 target
still has the other 39 budget orbits. No full-target result or publication-ready
claim follows from this source packet.

## Offline validation and provenance

`source-provenance.json` pins this module, its direct imports and the relevant
unchanged dependency/context files. `verify_static.py` checks those hashes,
import and declaration inventories, axiom-print coverage, absence of common
proof-bypass tokens, and balanced source delimiters after removing comments.
It writes `STATIC_REVIEW.json`.

From the workspace root:

```sh
python3 c3333-projection-cnf-review/verify_static.py
```

These checks establish source integrity only. They do not establish Lean syntax,
elaboration, logical soundness or kernel acceptance. No Lean runtime is present
on the local PATH. The hosted review must compile this module after
`Projection35Review` and `Encoding35`, and inspect all five axiom reports for
unwanted admitted dependencies before upgrading its status. No network request,
solver search, target search, lease change or external state mutation is part
of this packet.
