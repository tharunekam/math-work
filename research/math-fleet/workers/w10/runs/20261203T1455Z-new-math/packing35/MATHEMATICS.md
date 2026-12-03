# A214294: exact finite obstruction route

This is a research argument and a specification for the remaining proof. The
complete conjecture has not been proved or disproved. No search timeout is an
impossibility certificate. The five conditional Lean support modules now compile
and their 47 theorem declarations pass the axiom audit; they do not supply the
missing full-board certificate.

## Exact target and why side 35 would settle it

The registered statement says that for every natural n at least 17, the largest
number a(n) of pairwise disjoint V-pentomino placements in the ordinary n by n
board equals floor((n²−12)/5). A placement is one complete row and one complete
column of a 3 by 3 block through one of its corners. All four orientations are
allowed. The source is canonical statement blob
8e6f47db25dce111b34a67c5e5c0c7e474202d37.

For n=35 the prediction is 242. It would therefore suffice to prove that no
242-piece packing exists. Indeed, any packing with at least 242 pieces has a
242-element subfamily, which remains a packing. Excluding exactly 242 pieces
therefore bounds every packing by 241 and hence bounds the natural supremum by
241. Applying the conjecture at 35 would give the contradiction 242≤241.

This also justifies an existence-preserving search normalization. A 242-piece
packing covers exactly 5·242=1210 of the 1225 board cells, leaving exactly 15
holes. Searching exact fifteen-hole boards is sufficient to exclude every
packing with at least 242 pieces. It is not necessary to assume the published
universal upper bound or to exhibit a 241-piece packing for this disproof.

## An exhaustive corner normalization

Delete row 17 and column 17 for counting, using zero-based coordinates. The four
remaining 17 by 17 corner regions are disjoint. Their complement is a 69-cell
cross. In a board with at most fifteen holes, at least one of the four corners
has at most three holes: four corners with at least four holes each would already
contain at least sixteen holes. A rotation places a chosen small corner at NW.
This does not require a packing itself to have any symmetry.

The full-footprint corner catalogue at lania980 revision
495a5e2f373c278093b098f5fce14fea72b1bca0 has four two-hole patterns and 658
three-hole patterns. There are no patterns with zero or one hole. Its positive
witnesses were checked geometrically. Its completeness was independently
replayed here: the exact published exclusion CNF and the trimmed LRAT proof
matched their hashes, and the separate JavaScript checker verified all 21,705
retained RUP additions through the empty clause. This is an external
computational certificate, not a new Lean kernel receipt.

The two-hole cores, in local row/column coordinates, are

- P0={(2,3),(3,0)} and its transpose P1={(0,3),(3,2)};
- P2={(0,0),(0,2)} and its transpose P3={(0,0),(2,0)}.

Every three-hole pattern either contains exactly one of these cores or contains
none. There are 99 extensions of each of P0/P1, 150 extensions of each of P2/P3,
and 160 core-free patterns. Main-diagonal reflection fixes NW and pairs every
catalogue entry with a distinct entry. We may therefore normalize into three
disjoint macrofamilies:

1. A contains P0: 100 representatives, including P0 itself.
2. B contains P2: 151 representatives, including P2 itself.
3. C contains no core: 80 representatives, each with exactly three holes.

Every original catalogue pattern has an explicit identity-or-transpose map to
one representative. The saved JSON records all 662 maps and all indices, so this
is a finite classification with a checkable exhaustive cover, not a selection
of promising cases. The earlier lexicographic representative condition must be
replaced by this normalization, not conjoined with it.

In C all holes lie in a fixed 73-cell region, whose complete coordinates are in
source-audit/corner-macrofamilies.json. The other 216 cells of NW are covered.
In particular [7,17)×[7,17) is covered, and rows/columns 14 through 16 contain
no holes. These consequences are necessary, not sufficient, for a packing.

## Faithful Boolean encoding

There are 4·33²=4356 placements in the whole 35-square. Each has one Boolean
variable. Each board cell has a hole variable. At each cell, exactly one of its
incident placements and its hole variable is true. Full five-cell footprints
are used in all collision constraints, including footprints crossing a counting
boundary. Thus a physical packing gives a satisfying assignment to the geometry
clauses, and a geometry assignment gives an independently checkable packing.

Balanced unary counters represent whether a region has at least k holes, with
thresholds truncated at 16. The global bound negates threshold 16; exact-fifteen
normalization also asserts threshold 15. The merge equations include both
directions. Truncation cannot wrap a count: saturation preserves the fact of at
least sixteen holes, which the global constraint excludes. The original merge
implementation was independently checked on all 378,880 monotone profiles at
child lengths 1 through 16, plus actual counts through 64 to test saturation.

Each corner has a conditional catalogue. Its count is at least four, or one of
the complete 662 patterns is selected. A pattern selector asserts its listed
holes and negates the next cardinality threshold. This forces exactly the
listed hole set, including a two-hole pattern inside a corner otherwise allowed
three holes. In the at-least-four alternative there is no restriction to this
small catalogue. These clauses can therefore be applied to all four corners.

The current normalized input additionally requires the NW corner to have at
most three holes and selects a representative from A, B, or C. Three activation
variables provide an explicit propositional cover of those alternatives.

## Signed counting identities

Let F_i(S) sum (-1)^column over cells of S whose row is i modulo three. For one
V tile, its three row-residue sums are equal. The horizontal arm has alternating
sum equal to its endpoint sign, and each of the other two rows has a cell in
that endpoint column. The transposed identity gives three column-residue sums
G_i(S) with alternating row weights.

Consequently the four differences

    (F0−F2, F1−F2, G0−G2, G1−G2)

vanish on the union of disjoint tiles. On the whole 35-square their values are
(1,1,1,1), because residues 0 and 1 each occur twelve times and residue 2 occurs
eleven times, while an alternating sum across 35 cells is one. The holes must
therefore have those same four differences. The signed adder encoding has
independent gate and small-counter controls. These are necessary identities,
not a proof that color-compatible holes can be tiled.

## Additional prior geometric bounds

The remaining five published dependency certificates were also independently
regenerated and checked at their exact hashes. Together with the catalogue
certificate, they give at least two holes in every corner, prohibit two adjacent
corners from both having only two holes, and give at least twelve holes in all
four corners together. Thus at most three holes lie on the central cross when
the whole board has at most fifteen holes. These are prior results, credited to
their author, and their full replay receipts are retained. Their Lean bridges
remain part of any final kernel proof if these bounds are used.

## Checks that ruled out tempting shortcuts

The 40 budget orbits in the prior brief include corner totals 12,13,14,15. The
five highlighted twelve-hole cases do not exhaust fifteen-hole whole boards.
All-UNKNOWN runs have been recorded as such, with unvisited cubes separate.

The proposed bound of eight holes in a three-sided 17 by 35 half-board is false.
A supplied prior control contains 126 full, disjoint placements covering 590
of its 595 required cells, with just five holes. Forty occupied cells extend
outside that half-board; ignoring those footprints would make a false gluing
argument. The whole 35-square is not covered by this control.

A clean central region alone also does not force four central-cross holes: a
verified partial packing covers the tested central region except one cell, but
leaves 95 holes elsewhere. It does not violate the target fifteen-hole budget.

## Exact quadrant decomposition and current searches

The central cross is row 17 together with column 17. Exactly 756 of the 4,356
legal V placements meet this cross. Every other legal placement is wholly
inside exactly one of the four 17 by 17 quadrants, with 900 such placements in
each quadrant. Choosing the interface placements and the actual board holes
therefore leaves four independent exact-cover problems. Full five-cell
footprints are retained when checking collisions between interface placements.
For each remaining quadrant cell, exactly one incident interface or interior
tile, or its hole variable, must hold. Combining four solutions with a common
interface gives a physically checkable whole-board packing.

The previous geometric bounds give 207 directed hole budgets in 40 dihedral
orbits. One orbit is C3333X3: each quadrant has three holes and the cross has
three. A separate general model excludes that orbit explicitly and covers the
other 39. Whole-board rotations and reflections identify existence questions;
none of these normalizations requires a symmetric packing.

Three increasingly strengthened C3333 interface searches remain inconclusive.
The third reached 240 further interfaces and obtained 960 local UNSAT results;
the final database contains 56,472 necessary clauses, including the earlier
stage's clauses. Independent audits checked geometric component cuts, exact
quadrant assumptions, explicit resolution-based blocker substitutions, and
dihedral transports. The complete parent and clause logs are preserved in the
saved-evidence archive. These checks do not replace a final Lean certificate.

The first all-budget search, excluding C3333X3, ran for 601.89 seconds and
returned UNKNOWN. It reached 11 interfaces; all 44 quadrant checks returned
UNSAT and were independently replayed. Its 27,952 added clauses include
27,168 initial transported seeds. No budget orbit was declared exhausted.

The principal observed cost was finding a new interface: the exact local
checks were much cheaper. The next C3333 input therefore puts the four complete
quadrant CNFs directly into the main model. It has 18,642 variables and 352,737
clauses, preserves all 4,356 placements, and uses four disjoint private-variable
ranges. An independent rebuild matched SHA256
83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a.
Its 329 NW pattern representatives are justified by whole-board transpose,
which preserves this budget. The bounded run is in progress at this checkpoint.
A corresponding all-budget assembly and explicit budget partition are being
prepared separately.

## Stronger local clauses and their scope

A deletion-minimization pass produced 312 tile-only assumption cores that are
impossible under the complete three-hole corner catalogue. Each was replayed
with two independent SAT engines. Every retained core was then checked against
all four exact two-hole patterns in its quadrant, with every other interface
tile left free. All 1,248 cases were UNSAT in both CaDiCaL300 and MiniSat22.
Sixteen supplied two-hole geometric witnesses passed the positive controls.

Together with the independently replayed prior bound excluding zero and one
hole, and completeness of the two/three-hole catalogue, these produce clauses
of the form "the quadrant has at least four holes, or the tile core fails."
The positive at-least-four guard remains mandatory. The exact assumption sets,
both engines' cores, prerequisite hashes, and ready clauses are saved under
profile-enumeration/two-hole-extension-20261203T164952Z/. They are computational
research exclusions, not newly accepted Lean statements.

An enumeration also found 2,000 distinct realizable NW interface profiles. It
stopped at its profile limit and is explicitly incomplete. Two apparent
backbone exclusions were independently confirmed; a third empirical candidate
was refuted by a saved SAT witness. The enumeration is not used as an exhaustive
list of possible interfaces.

## Kernel-checked conditional support

GitHub Actions run 47151169345, on worker commit
817080fdeb432d02671c627dac146354c2ecc719, compiled Geometry35, Sinz35,
Encoding35, Rup35, and CertificateBridge35 against the pinned statement,
formal-conjectures revision, Mathlib revision, and Lean 4.33.1 compiler. All 47
reported theorem axiom sets are contained in {propext, Classical.choice,
Quot.sound}. The successful artifact's SHA256 is
cbdf9de69c461741d82c7cc12e463941659ba4fdb12ddaee793217ecc85bb9c3.
The downloaded artifact and job-log receipt agree; all five current source
hashes match the receipt. The evidence is under
lean-audit/verification/hosted-817080fdeb43/ and saved-evidence/20261203T1650Z/.

The support is conditional: it establishes a geometry/encoding/certificate
framework. No complete size-35 certificate has been supplied, and the official
full-target checker has not accepted an A214294 submission. In particular,
helper_check_passed=true and full_root_accepted=false are both intentional.

## Remaining obligation

The decisive missing result is an UNSAT proof for every normalized fifteen-hole
35-square case, or a valid packing witness. A witness with 242 pieces would
settle this finite case but would not settle the all-n conjecture. An exhaustive
UNSAT result, connected to the original geometry and replayed in Lean with the
allowed axioms, would refute the complete conjecture. None of the current
timeouts, catalogue classifications, or conditional Lean modules supplies that
missing result.
