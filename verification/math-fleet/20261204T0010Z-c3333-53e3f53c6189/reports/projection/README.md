# Physical region projection for the C3333 component bridge

`Projection35Review.lean` adds eight short theorem bodies over the existing
`Geometry35` and `Component35Review` definitions. It is a new, isolated source
file; no frozen helper, research source, target state, lease or remote repository
was changed. **The source has not yet been compiled.** Static review is not a
Lean kernel verdict.

## What this removes from the proof obligations

The existing `ComponentReview.impossible_of_catalog_separator` assumes both
that every tile has five cells and that each component cell is covered by a tile
or belongs to the asserted hole set. The final theorem here obtains both facts
from the official `OMA.S_oeis_a214294.IsPacking` definition and the actual hole
set `domain ∩ holes n F`.

The local projection keeps every member of the physical packing whose footprint
meets the domain. It keeps the whole footprint. Thus a tile crossing the inner
boundary is retained with all five cells, and global disjointness remains
available. This matches the geometric interpretation needed by the saved
quadrant oracle, which explicitly enumerates every legal tile meeting its
quadrant and splits them into shared interface and internal placements.

The module is generic in the board size and the chosen finite domain. It does
not assume a quadrant shape or a particular DIMACS variable numbering.

| Declaration in `Packing35.ProjectionReview` | Result |
|---|---|
| `project_subset` | The region projection contains only tiles of the original family. |
| `project_isPacking` | Projection of an official packing is an official packing. |
| `project_covers` | A cell inside the domain is covered by the projection exactly when it is covered globally. |
| `regionHoles_eq` | Local projected holes equal `domain ∩ holes n F`, assuming the domain is inside the board. |
| `packing_tile_size` | Each tile in an official packing has five cells. |
| `region_covered_or_hole` | Every domain cell is a projected hole or lies in a projected tile. |
| `region_hole_or_unique_tile` | In a physical packing, that covering tile is unique. |
| `impossible_of_physical_catalog_separator` | The generic small-component contradiction, specialized to the official packing and actual local holes. |

The file contains one `#print axioms` command for each of its eight theorems.
All eight reports must be checked in the real Lean run, including absence of
`sorryAx` from the transitive dependencies. The target statement's admitted
conjecture is not used by any of these new declarations.

## Exact remaining hypotheses of the final theorem

The final theorem takes an official packing `F`, a whole local `domain`, a
possibly smaller `component`, and a finite `catalog`. It still requires:

1. `domain ⊆ board n` and `component ⊆ domain`.
2. `component.card < 5`.
3. Every selected whole tile meeting the component is contained in it. This is
   the geometric closure premise for the projected packing; the theorem does
   not infer closure from the saved boundary/blocker records.
4. The actual local hole set `domain ∩ holes n F` belongs to the catalog.
5. No catalog pattern contains every component cell.

There is no new tile-size assumption and no new covered-or-hole assumption.
There is also no arbitrary supplied hole set standing in for the physical one.

## Validation and provenance

`source-provenance.json` pins the new module, both direct Lean imports, the
official statement snapshot, the source quadrant oracle, and the two audit
documents that identify the remaining component obligations. The unchanged
`Geometry35` copy is compared byte for byte against the frozen source snapshot
at `d29d7f9d190fbd19a99c676c38194ee0cb184cfe`. The unchanged `Component35Review`
copy is compared with the source review file already present in the workspace.

`verify_static.py` checks these pins, the exact import and theorem inventories,
one-to-one axiom-print coverage, prohibited proof-bypass tokens, and source
delimiter balance after stripping Lean comments. It writes `STATIC_REVIEW.json`.
These are source-integrity checks, not a Lean parser, elaborator or proof
checker. No SAT search, certificate replay or network request is involved.

From the workspace root:

```sh
python3 c3333-next-bridge/verify_static.py
```

The coordinator also reviewed the source against the actual imported
definitions and reported no concrete logical or elaboration defect. A genuine
Lean compilation is still required. The source and eight-theorem inventory
were supplied to the isolated hosted-review packet assembler for inclusion
after `Geometry35` and `Component35Review`.

## Smallest next semantic work

After compilation, specialize `domain` to a concrete quadrant and connect the
saved interface/internal tile enumeration to `project domain F`. Then discharge
component closure from the retained finite boundary and blocker records. The
catalog separator is a finite catalog fact; catalog membership still requires
the catalog classification and its physical encoding bridge.

The full C3333 argument additionally needs the physical assignment to the
specific interface and local CNFs, auxiliary-variable witnesses, justified
symmetry transport and transpose normalization, and checked use of all retained
strengthening premises. A214294 as a whole still needs the other 39 hole-budget
orbits. This module establishes no full-target or publication-ready conclusion.
