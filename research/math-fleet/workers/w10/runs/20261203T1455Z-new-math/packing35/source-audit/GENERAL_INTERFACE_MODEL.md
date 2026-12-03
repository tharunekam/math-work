# All-budget 35-square interface relaxation

## API and stable semantic IDs

`strategy/general_interface_model.py` exports:

```python
model = build(total_holes=15, normalize_small_corner=True, prior_bounds=True)
```

It performs no solver calls or file writes. The first 756 variables are exactly
the interface tile IDs in `interface_model.py`, with complete five-cell
footprints. Hole variables for all 1,225 cells occupy IDs 757 through 1981 in
sorted `(row,column)` order. The 325 interface-coverage variables occupy IDs
1982 through 2306 in sorted cell order. These three ID ranges are identical
in the 15-hole and 20-hole builds. Auxiliary and flag IDs depend on the chosen
counter cap and must be read from the returned maps.

The returned keys include `tiles`, `holes`, `covered`, `cross_holes`, `flags`,
`quadrant_count_bits`, `cross_count_bits`, `all_quadrant_count_bits`,
`total_count_bits`, `area_bits`, `variables`, `clauses`, and `metadata`.
`flags[q]` contains all 662 original catalog rows, each with `flag`,
`catalog_index`, global `holes`, `hole_count`, and `score`.

For every stored unary bit, `quadrant_count_bits[q][k]` means the quadrant has
at least `k+1` genuine holes. Cross and combined thresholds use the same
convention. All unary counters are balanced exact totalizers truncated at
`total_holes+1`.

`verify(model, assignment)` checks all CNF clauses and the resulting physical
interface. `exact_assumptions(model, interface_tiles, all_hole_cells)` fixes
all 4,954 semantic variables, leaving circuit auxiliaries for a checker.
`cnf_hash(model)` hashes the exact deterministic DIMACS representation.

## Geometry and hole meaning

Only tiles meeting the central cross are selected in this relaxation. Their
full footprints are retained, and pairwise overlap is excluded at every
footprint cell. A coverage variable is equivalent to the disjunction of
selected interface tiles at that cell.

At a cross cell, its explicit hole variable is exactly the complement of
interface coverage. A tile omitted from this relaxation lies wholly inside
one quadrant and cannot cover a cross cell. Within a quadrant, a hole cannot
overlap selected interface coverage, but a cell with both variables false is
intended for an omitted internal tile.

## Counts, catalogs, and priors

The global number of holes is exactly the requested total. With checked prior
bounds enabled, each quadrant has at least two holes, adjacent quadrants cannot
both have two, the four quadrants together have at least twelve, and the cross
has at most `total_holes-12` holes. These use the independently replayed
corner9, depth12, A0, A2, and B lemmas.

For every catalog flag with hole set H, the model asserts that every listed
cell is a hole and the quadrant has at most `|H|` holes. Therefore a true flag
means exact equality with H. Distinct flags cannot both be true. If the
quadrant has fewer than four holes, a clause requires one flag; otherwise all
flags are false because each entails an upper bound of two or three. Per-cell
support clauses are guarded by the `count>=4` bit. This preserves the complete
four two-hole and 658 three-hole patterns without constraining larger hole
sets to a catalog pattern.

When enabled, the sole normalization is NW having at most three holes. Every
board with at most fifteen total holes has at least one such quadrant, since
four quadrants with at least four holes would already contain sixteen. A board
rotation can place that quadrant at NW. No diagonal normalization or other
fixed hole pattern is imposed. The API rejects this normalization above
fifteen holes, where the pigeonhole argument is insufficient.

## Interface balance constraints

In any full extension, each quadrant decomposes into genuine holes, cells
covered by selected interface tiles, and a disjoint union of whole internal
Vs. Consequently:

\[
|H_q|+|I_q|\equiv289\pmod5,
\qquad D(H_q)+D(I_q)=(1,1,1,1).
\]

The implementation counts all quadrant-hole variables plus its 64 interface
coverage variables, and excludes binary sum values outside residue four
modulo five. It separately enforces all four signed-score equations with
the previously checked full-adder counter implementation. The equations are
necessary because every whole internal V has area five and zero signed score.
They do not assert that an arbitrary truncated interface footprint has zero
score by itself.

The frame helper contributes 240 clauses whose two tiles both belong to the
interface. Each has the form `quadrant_ge4 OR NOT tileA OR NOT tileB`. Two
selected Vs forming the border of a 3-by-4 or 4-by-3 rectangle force its two
inner cells to be holes. The helper requires this pocket to lie in one quadrant
outside its outer 9-by-9 corner; the checked outer-corner lower bound supplies
two additional holes. These frame cuts are omitted along with other optional
prior-dependent cuts when `prior_bounds=False`.

## Controls and limitations

The default 15-hole model has 20,927 variables and 165,216 clauses. Its
SHA-256 is `3c2ab106f11f8b85348baca2bc6db374bfb534bf772df52841b79d5d8e9da2bb`.
The unnormalized 20-hole model has 21,399 variables and 178,696 clauses, with
SHA-256 `0b31642b2183706ea3ba8c6ea27cc55261ac461eb001022472c5c6bb347248c2`.

`check_general_interface_controls.py` checks the saved C3333X3 interface
candidate 226 at fifteen holes and both published 241-tile full boards at
twenty holes. Every semantic variable is fixed by exact assumptions. The
twenty-hole controls disable normalization and include quadrants with four,
five, and six holes, exercising the conditional-catalog behavior. The four
two-hole catalog choices are checked locally in every quadrant. An explicit
pair of overlapping interface tiles is a negative control.

These controls validate the relaxation and its implementation, not the
existence of a 242-tile full packing. The candidate's quadrant interiors are
still omitted. Proving this necessary relaxation impossible would exclude
242-tile packings, but requires a certificate and the semantic bridge. A
packing with more than 242 tiles would contain a 242-tile subpacking, so
excluding exactly fifteen holes suffices for the intended 241-tile upper bound.

No Lean kernel verification or complete solution is claimed by this model.
