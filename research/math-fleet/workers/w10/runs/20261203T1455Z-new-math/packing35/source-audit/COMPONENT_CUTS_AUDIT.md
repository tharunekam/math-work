# Independent audit of closed-component cuts

## Judgment and exact scope

The eleven cuts in `strategy/interface-component-cuts.json`, SHA-256
`699b1a84619a2b520ebc62b3755928941cf4e35f113a9ed1f690bd0b546a029c`, are sound
necessary conditions for a full physical packing extending the **C3333X3**
interface model. The seven proposed strengthenings that have a boundary
independent of the corner pattern are also sound. Their clauses and supporting
geometry are saved independently in `component-cut-audit/details.json`.

The audited interface CNF SHA-256 is
`b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de`.
It has 11,258 variables and 75,228 clauses. Its case requires exactly three
actual holes in each of the four 17-by-17 quadrants and exactly three holes
on the central cross. This is one full-board budget case, not all possible
15-hole boards.

## What the interface encoder means

The selected physical tiles are the legal whole V pentominoes that meet the
central cross. The encoder retains their complete five-cell footprints and
excludes overlap at every one of those cells, including cells in quadrants.
All 756 such placements are present. Every other legal V lies entirely in
one quadrant; there are 3,600 such placements, omitted from this relaxation.

For each cell touched by an interface candidate, the variable `covered[p]`
is equivalent to the disjunction of the selected candidates covering p.
For each cross cell, its hole variable is the Boolean complement of its
coverage variable. The exact sum constraint therefore really counts the
three cross holes.

Each quadrant has exactly one selected flag among the 658 catalog patterns
with exactly three holes. The at-least-one clause and the cap-two exact
totalizer with its second output false enforce this. The selected flag
forbids interface coverage of its three listed holes. Every full C3333X3
packing maps to the flag corresponding to its actual three corner holes,
using the independently replayed catalog-completeness lemma.

The selector does **not** assert that all other quadrant cells are already
covered in the relaxed CNF. They must be covered by a *full extension*.
This distinction is why the cuts can exclude the saved SAT interface model
while remaining necessary for every full packing.

The per-quadrant area and signed-score conditions are also necessary. A
quadrant has 289 cells, three genuine holes, some cells occupied by interface
tiles, and a disjoint union of wholly internal tiles in any full extension.
Thus its interface coverage has area congruent to 1 modulo 5, and its signed
score plus its hole score equals the quadrant score `(1,1,1,1)`. Every whole
V has zero in each of the four signed-score coordinates. These equations use
the existence of a full extension; they do not incorrectly impose a global
zero score on a truncated tile footprint.

## Closed-component lemma

Let R be a set of cells in one quadrant. Let B be a fixed set of selected,
pairwise disjoint whole V tiles, all disjoint from R, and X a fixed set of
genuine cross holes. Fix a selected quadrant pattern H.

Suppose every in-board orthogonal neighbor of R outside R lies in a tile of
B, in X, or in H. Suppose also that R is disjoint from H. If these selected
tiles, cross-hole literals, and exact-pattern flag all remain true in a full
packing, every cell of R must be covered.

Every V is connected in the four-neighbor grid. A tile meeting R and leaving
R has a path along its own cells that crosses to an orthogonal neighbor
outside R. Such a neighbor is blocked: it is a genuine hole or is occupied
by a selected tile disjoint from R. Therefore no selected tile covering R
can leave R. Consequently R must be a disjoint union of whole V tiles.
Its area must be divisible by five and all four signed scores must vanish.

Whenever either invariant fails, the clause

`NOT pattern_flag OR (OR NOT selected_blocker_tile) OR (OR NOT cross_hole)`

is necessary for a full extension. The current eleven records have exactly
these properties. The boundary is computed in the **whole board**, not merely
inside the current quadrant. Hence central-cross adjacency is included.
The auditor also checked every legal tile that intersects R and leaves R:
each hits a recorded blocker. This directly addresses possible future
interface tiles. No additional positive interface-tile literals are needed
for these closed boundaries.

If even one relevant boundary cell were unblocked, that shorter argument
would fail. In a different method that reasons only about the residual
interior after the current interface selection, omitting all future
interface-tile alternatives would then require a separate justification.

## All-pattern strengthening

Suppose the entire boundary of R is blocked by B and X **without relying on
any current corner-pattern hole**. This closure is unchanged when the selected
corner pattern changes. For any alternative exact hole pattern H, a full
extension must tile `R minus H` by whole V tiles. Therefore define the admissible
patterns by both necessary tests:

1. `|R minus H|` is divisible by five;
2. `score(R minus H) = (0,0,0,0)`.

The stronger valid clause is

`(OR admissible_pattern_flag) OR (OR NOT selected_blocker_tile) OR (OR NOT cross_hole)`.

It is safe for H to remove cells inside R: the tests explicitly use `R minus H`.
It is safe for H to change outside R: the closed boundary is already fixed
by B and X. A pattern trying to make a fixed selected-tile cell a hole is
inconsistent with the base interface model, which can only weaken this clause
if such a pattern happens to survive the invariant tests.

The independent enumeration of all 658 alternatives gives:

| Original cut index | Quadrant | Admissible original catalog indices |
|---|---:|---|
| 1 | 0 | 50, 256, 317 |
| 3 | 1 | 234 |
| 4 | 1 | 48, 107, 252, 315 |
| 6 | 2 | none |
| 7 | 2 | 34, 240 |
| 8 | 2 | none |
| 10 | 3 | none |

The three empty lists give particularly short clauses in the pinned interface
variable map:

```text
-483 -486 0
-467 -470 0
-571 -574 0
```

These unguarded 658-pattern clauses are specific to an exactly-three-hole
corner. A model allowing two-hole corners must include the two-hole pattern
alternatives or guard the clause by the three-hole case. A model allowing
four or more corner holes needs a corresponding guard or a proof covering
those additional possibilities. They must not be copied unguarded to the
general whole-board model.

## Reproduction and certification boundary

Run `python3 -B packing35/source-audit/audit_interface_component_cuts.py` from
the workspace root. The script checks the pinned base hash, verifies the
saved SAT assignment against every interface clause, checks all 4,356 legal
tile footprints for connectedness and zero signed score, checks all flag
coordinates, and audits all eleven boundaries and seven all-catalog clauses.
It saves the exact reviewed inputs and independent receipts under
`source-audit/component-cut-audit/`. It starts no solver and changes no shared
encoder or control state.

These are geometric consequences of **full extension**, not RUP consequences
of the initial interface CNF. An LRAT refutation after adding them would still
need the projection and component lemmas connected to the full-board theorem.
This audit is an ordinary mathematical proof plus finite geometry checks;
it is not a Lean kernel certificate and does not settle the full conjecture.
