# Semantic D4 transport of interface clauses

## API

`packing35/strategy/interface_symmetry.py` provides:

```python
from interface_symmetry import SymmetryTransport

transport = SymmetryTransport(model)
for image in transport.orbit(clause):
    new_clause = image["clause"]
    transform_ids = image["transform_ids"]
```

Each distinct clause image is returned once, with all transform IDs producing
it. Clauses are numerically sorted and repeated literals are removed. Signs
are preserved. Empty and tautological clauses retain their ordinary meanings.
The input clause and model are not modified.

Other public methods are `map_point(point, transform_id)`,
`map_variable(positive_id, transform_id)`,
`map_literal(signed_literal, transform_id)`,
`transform_clause(clause, transform_id)`, and `manifest()`.
`quadrant_maps[g][q]` gives the destination quadrant. Public maps are read-only.

Exactly 3,457 semantic variables are supported:

- 756 interface tiles, IDs 1 through 756;
- 2,632 exact three-hole corner-pattern flags;
- 69 genuine cross-hole variables.

Covered-cell, counter, adder, and private oracle variables are rejected with
`UnmappedVariableError`. DIMACS terminating zero is not a literal and is
rejected. No solver is imported or called.

## Geometry and finite map verification

With zero-based board coordinates, the eight named maps are:

| ID | Image of `(r,c)` |
|---|---|
| identity | `(r,c)` |
| rot90 | `(c,34-r)` |
| rot180 | `(34-r,34-c)` |
| rot270 | `(34-c,r)` |
| reflect_rows | `(34-r,c)` |
| reflect_columns | `(r,34-c)` |
| transpose | `(c,r)` |
| anti_transpose | `(34-c,34-r)` |

Each is a bijection of the 35-by-35 board preserving orthogonal adjacency.
Each preserves the central cross and permutes the four quadrants. Every legal
whole V footprint maps to a legal whole V footprint. Consequently a full
packing maps to a full packing with the same number of tiles and holes.

A tile variable is mapped by its complete five-cell footprint, avoiding any
orientation-convention shortcut. A flag is mapped by its full three-cell hole
set and destination quadrant. A cross-hole variable is mapped by its cell.
The implementation verifies that all required target entries exist, every
map is a bijection within its semantic class, identity fixes all variables,
each map has an inverse, and all 64 group compositions agree on all 3,457
variables. Thus it checks 21,056 catalog images and 221,248 composition images.

The independent audit uses centered 2-by-2 matrices instead of the implementation's
coordinate branches. It checks all 9,800 point images, all 34,848 images of
the 4,356 legal full-board V placements, and both signs of every supported
variable. It also verifies the emitted orbits of every clause in the previously
audited 2,239-cut prefix and the available saved quadrant-core controls.

## Why a valid clause transports

For a physical packing P, interpret a tile variable as membership of that
whole tile, a cross-hole variable as that cell being uncovered, and a corner
flag as equality of that corner's actual hole set with its named three-hole
pattern. In C3333X3 exactly one such flag is true in each quadrant.

For every symmetry g and semantic variable v, the truth value of `g(v)` in
`g(P)` is the truth value of v in P. This follows directly from the three
geometric definitions above. The same identity holds for negative literals
because their signs are preserved.

Let C be a clause satisfied by every full C3333X3 packing. For any such packing
P, the inverse image `g^-1(P)` is also a full C3333X3 packing, so it satisfies C.
The truth-value identity implies that P satisfies the transported clause `g(C)`.
Thus every symmetry image is also necessary for a full extension.

No mapping of adder or counter variables is needed. The claim concerns physical
packings and their semantic variables, not a syntactic automorphism of every
clause in the particular CNF encoding. Transporting a clause does not prove
that the original clause was valid; its component proof or checked oracle core
remains a prerequisite.

## Exact-quadrant assumption cores

The quadrant oracle uses exact coverage of one quadrant, all legal wholly
internal V tiles, the shared interface tiles meeting that quadrant, and one
exact three-hole catalog pattern. Its assumption literals use only the shared
tile variables and that quadrant's pattern flag.

If these assumptions have no exact quadrant extension, their negations form
a necessary clause. Applying g maps the quadrant, its internal and interface
placements, and its exact hole pattern to the corresponding geometry in
`g(q)`. Both present and absent interface tiles are transported: a negative
assumption becomes a negative assumption for the mapped tile, so the learned
clause may contain a positive mapped tile literal. Dropping or flipping those
signs would be unsound; the implementation preserves them exactly.

This is conditional on the original UNSAT/core justification. The symmetry
audit does not rerun the oracle and is not a replacement for a proof trace.

## Use in a general corner-budget model

Current geometric component cuts and current exact-quadrant cores use only
the chosen quadrant's exactly-three-hole catalog. They do not require the
other quadrants to have three holes, the cross to have exactly three holes,
or the whole board to have exactly fifteen holes. A recorded cross-hole literal
only needs to mean a genuine hole; recorded blocker tiles only need their
ordinary physical meanings.

After translating every semantic variable into a general model's IDs, a
uniform guard for the local exactly-three-hole premise is

```text
NOT count_ge3[q] OR count_ge4[q] OR original_clause
```

For a symmetry image, use the transformed quadrant `g(q)`. Add these guards
before final deduplication: one orbit record can combine several transform
IDs, and those IDs can map the source quadrant differently even when the
unguarded clause images coincide. Exact oracle cores can omit their pattern
flag, so an explicit local-budget guard is a safe uniform rule.

The current transport class is deliberately tied to the C3333X3 semantic
table. A general model has different hole and flag IDs and must translate by
meaning rather than reuse the numeric IDs unchanged.

## Artifacts and limits

Run `python3 -B packing35/source-audit/audit_interface_symmetry.py` from the
workspace root. The receipt is `source-audit/interface-symmetry-receipt.json`.
This is finite geometry and software verification plus an ordinary proof of
validity transport. No SAT job or Lean kernel check is performed, and no full
packing conjecture is claimed solved.
