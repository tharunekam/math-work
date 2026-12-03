# Exact join of the two 17-by-35 half projections

All coordinates are zero based. Let the required upper half be rows 0 through
16, the required lower half rows 18 through 34, and the middle row be row 17.
A legal V pentomino has canonical tuple `(r,c,a,b)`, where `(r,c)` is the top
left of its 3-by-3 bounding box and `a,b` are 0 or 2. Its five cells are
`{(r+a,c+k): k=0,1,2} union {(r+k,c+b): k=0,1,2}`.

## The exact interface lemma

An upper projection U is a physical packing of legal whole tiles, every one
of which meets the required upper half. A lower projection L is defined in
the same way. Thus every selected tile retains all five cells even when
some fall outside its required half. Let:

- S_U and S_L be the selected tiles with bounding-box anchor row 16;
- M_U and M_L be the occupied-cell masks on row 17;
- h_U and h_L be the numbers of uncovered cells in the two required halves.

There exists a full-board packing whose exact upper and lower projections
are U and L if and only if:

1. S_U = S_L as sets of global canonical tile tuples; write this common set S.
2. M_U intersect M_L is exactly the middle-row footprint of S.

When these conditions hold, the union of the two tile sets, with S included
once, is that full packing. Its number of holes is

\[
h_U+h_L+35-|M_U\cup M_L|.
\]

In particular it has 242 tiles exactly when this expression is 15, since
the board has 1225 cells and every tile covers five cells.

### Proof

Every V spans exactly three consecutive rows. A tile meets the upper required
half precisely when its anchor row is at most 16, and meets the lower required
half precisely when its anchor row is at least 16. Therefore the tiles meeting
both halves are exactly the anchor-row-16 tiles. Every tile meets at least one
required half. An anchor-row-16 tile has exactly one cell on row 17.

If U and L are exact projections of one packing, their anchor-row-16 tile
sets agree. Any cell occupied by both projections must be covered by the same
shared tile; conversely every cell of a shared tile is occupied by both. This
proves the two necessary interface conditions.

Conversely, assume the two conditions. Within each projection, all selected
tile footprints are disjoint by hypothesis. Any overlap involving a tile of
S and a different tile is already excluded within U or L, since S belongs
to both. A tile in U outside S has anchor row at most 15 and therefore no cell
below row 17. A tile in L outside S has anchor row at least 17 and therefore
no cell above row 17. Such two tiles could intersect only on row 17. The
second interface condition excludes exactly those intersections. Hence the
union, after identifying the shared tiles, is a physical packing.

No L-only tile reaches the required upper half, and no U-only tile reaches
the required lower half. Its projections are therefore exactly U and L and
its required-half holes remain h_U and h_L. The only other cells are in row
17, where the occupied mask is the union of the two masks. This proves the
hole-count formula and sufficiency.

The word **exact** matters. Arbitrary partial packings may have a legal union
even if their anchor-row-16 tile sets differ: a tile absent from one partial
packing could fill some of its recorded holes. Such partial packings are
not the exact projections described by this lemma, and their original hole
counts cannot in general be combined with the displayed formula.

## Audit of the published five-hole upper-half control

The input is `prior-controls.json:pair17-2-3-c0` from the pinned release at
<https://gist.github.com/lania980/856178980c492ca971b36582403e0028>, revision
`495a5e2f373c278093b098f5fce14fea72b1bca0`. The source file SHA-256 is
`8259999115d90040ca253ca2a0fdeaade3091bd7c897621bb557f01b802e23ff`.

This control has 126 disjoint legal whole tiles and five upper-half holes:
`(0,3), (0,29), (0,33), (2,29), (3,2)`.
It has ten anchor-row-16 tiles. Seven have their horizontal arm in row 16,
and three in row 18. Their middle-row cells lie in columns
`3,6,7,14,15,18,21,27,28,33`.
The complete row-17 occupancy has 24 cells, with columns
`0,1,2,3,4,5,6,7,10,11,14,15,16,17,18,21,22,23,24,25,27,28,33,34`.
The full tile list and all reflected lists are saved in `half-join-profiles.json`.

Use R for reflection of rows, `(r,c,a,b) -> (32-r,c,2-a,b)`,
and C for reflection of columns, `(r,c,a,b) -> (r,32-c,a,2-b)`.
The four tested pairs are U/R(U), U/RC(U), C(U)/R(U), and C(U)/RC(U).

| Upper | Lower | Common shared tiles | Middle-mask intersection | Collision cells after deduplicating common tiles |
|---|---|---:|---:|---:|
| U | R(U) | 0 | 24 | 56 |
| U | RC(U) | 2 | 15 | 37 |
| C(U) | R(U) | 2 | 15 | 37 |
| C(U) | RC(U) | 0 | 24 | 56 |

All four pairs have different full shared-tile sets and fail the exact join.
There is also a quick cardinality obstruction for these four pairs: both
middle-row masks have size 24, so their intersection in a row of width 35
has size at least 13. A common shared set would permit only ten intersection
cells. Thus none of these reflected copies can serve as the missing half.
This does not exclude a different lower-half packing.

For any exact 15-hole completion of this specific upper witness, compatibility
would force the lower mask size to satisfy `|M_L| - h_L = 11`, since
`15 = 5 + h_L + 35 - (24 + |M_L| - 10)`.
For example, a different five-hole lower projection would need middle-mask
size 16. The row-reflected published control has size 24 and cannot do this.

## Reproduction and limits

Run `python3 -B packing35/source-audit/audit_half_join.py` from the workspace
root. This independently reconstructs the cell sets, verifies every source
and reflected tile is legal and disjoint within its projection, records all
four complete pairings, and writes `half-join-receipt.json` with SHA-256 hashes.
It also checks all 4356 legal placement footprints and the reflection formulas,
and all 17424 potentially intersecting U-only/L-only boundary placement pairs.

This is a finite geometry audit and an ordinary proof of the interface lemma.
It does not run SAT or enumerate new profiles, it is not a Lean kernel check,
and it does not settle the full 35-by-35 packing conjecture.
