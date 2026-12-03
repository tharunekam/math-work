# A three-family classification of small 17-square corner hole sets

This is a finite consequence of lania980's complete corner catalog at revision 495a5e2f373c278093b098f5fce14fea72b1bca0. The catalog-exhaustiveness LRAT has now been regenerated, matched to the published hash, and independently replayed to the empty clause. No Lean-kernel proof of this classification is claimed yet.

## Statement

Let H be the hole set in an ordinary 17 by 17 outer corner of a V-pentomino packing, allowing pieces to cross the two inner counting boundaries with their full five-cell footprints. Suppose H has at most three cells. After optionally transposing the whole board while keeping this corner at NW, exactly one of these normalized catalog families applies:

1. Macro A: H contains P0 = {(2,3),(3,0)}.
2. Macro B: H contains P2 = {(0,0),(0,2)}.
3. Macro C: H has exactly three cells, contains none of the four two-hole cores, and is contained in the explicit 73-cell region E saved in corner-macrofamilies.json.

Macro C here means the core-free NW family. It is not the earlier full-board budget named C=(3,3,3,3).

The other two cores are P1={(0,3),(3,2)} and P3={(0,0),(2,0)}. Transpose exchanges P0/P1 and P2/P3.

## Exact finite verification

The original catalog has 662 distinct patterns: four with two holes and658 with three. No pattern contains two distinct complete cores. Its transpose action has no fixed pattern.

| Family | Original patterns | Chosen representatives | Two-hole reps | Three-hole reps |
| --- | ---: | ---: | ---: | ---: |
| A: normalize to P0 | 200 | 100 | 1 | 99 |
| B: normalize to P2 | 302 | 151 | 1 | 150 |
| C: core-free | 160 | 80 | 0 | 80 |
| Total | 662 | 331 | 2 | 329 |

The representatives in A are every pattern containing P0; those in B are every pattern containing P2. In C, use the lexicographically smaller sorted encoded pattern in each transpose pair. The code of cell (r,c) is 64*r+c. Indices are zero-based positions in the unchanged local-controls.json record order.

corner-macrofamilies.json contains:

- macros.A/B/C.representative_indices, with exactly100/151/80 indices.
- normalization_by_input, an explicit identity/transpose mapping for every input index0 through661.
- transpose_index_by_input, an involution.
- all_representative_indices and all_representative_indices_macro_order.
- The four cores' actual catalog indices and indices within the filtered two-hole list.
- The73 allowed cells and216 forced-covered cells for C.

Every chosen representative has exactly two original preimages. The representative sets are disjoint. The reproducible verifier checks every one of these assertions:

    python3 -B classify_corner_macros.py

The receipt is corner-macrofamilies-receipt.json. This proves finite catalog bookkeeping; its geometric application depends on the catalog-exhaustiveness lemma and on valid board rotation/transpose.

## Geometry of the exceptional family

E is transpose-invariant. Its73 cells force216 cells of the corner to be covered. Some convenient consequences are:

- Every hole has both coordinates at most13: rows14,15,16 and columns14,15,16 of the corner are hole-free.
- The entire inner10 by10 square [7,17) by[7,17) is hole-free.
- The rectangles [4,17) by[8,17) and[8,17) by[4,17) are hole-free.
- A hole outside the outer9 by9 square must lie in one of the first three rows or columns.
- A hole with a coordinate at least12 lies on the outermost row or column.

These are genuine consequences of the complete finite list, not coloring conditions. The first bound is sharp within the open-corner catalog: {(0,1),(0,6),(0,13)} occurs. The inner10-square bound cannot be enlarged to the inner11-square: {(2,2),(2,3),(6,7)} occurs. Both have supplied physical witnesses.

If all four corners belong to the core-free family, all quadrant holes lie outside the central seven-row/seven-column cross (rows14 through20 or columns14 through20). Any holes in that wide cross lie on the actual middle row17 or column17. For a fifteen-hole board there are exactly three middle-cross holes in total. In particular, the central21 by21 window [7,28) by[7,28) is hole-free off its middle lines.

This does not by itself contradict a packing: pieces may enter or leave these clean regions. Boundary compatibility still needs an additional argument.

## What local propagation does and does not establish

A separate finite experiment considered all1,152 physical V placements meeting the17-corner and retained every footprint in the surrounding19 by19 square. Starting from each exceptional exact hole set, it repeatedly selected a tile only when an unresolved required cell had exactly one remaining covering placement, and removed every overlapping candidate on all five cells.

Depending on the pattern, this sound propagation forced zero through ten tiles. For every one of the160 exceptions, none of those forced tiles crossed the17-corner's inner boundary. The saved data are structural/exception-singleton-profiles.json.

This is not an exhaustive classification of all boundary profiles, and it does not show that no further tile is logically forced. A single supplied packing witness has not been used as evidence of a unique or mandatory boundary configuration.

## Using the three macro families in the whole-board model

Any35-square packing with at most15 holes has a17-corner with at most3 holes; otherwise its four disjoint corners already contain at least16. Rotate that corner to NW, then use the transpose normalization above.

Maintain the overlapping constraints whole-board holes<=15 and NW holes<=3. The invalid partition NW<=3/rest<=12 must not be used, since it loses the NW2/rest13 case.

For macro activation in a normalized catalog model:

- A may force the two P0 cells to be holes.
- B may force the two P2 cells to be holes.
- C may force every NW cell outside E to be covered.

If activation is intended to mean an exact catalog macro, connect it to the disjunction of the corresponding saved representative indices. A single OR over the331 selected representatives is an explicit symmetry-representative condition justified geometrically, not an axiom that every unconstrained Boolean model already satisfies.

The transpose normalization is safe for the full-board model and symmetric global bounds. It must not be reused without checking invariance in an asymmetric regional family such as fixed NE=3 with a different SW allowance.
