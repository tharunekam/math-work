# Classification once the distance graph has a proper cut

Session `sess-20261210-0059-a615`, problem `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2`.

## Scope and use

`ClassifierPetersenClassification.lean` exports `Cage70.Petersen.classify_five_either`.
Given `h : ValidInc 35 R` and a five-center clique in either orientation,
the result is `Supports canonicalB canonicalC R`. The six literal vectors in
`ClassifierPetersenModels.lean` coincide with all six model vectors in
upstream blob `c8d6e2b17edd334aca4e02370ba035aa93f27e95`.
The distance-cut bridge `Cage70.Fiber.petersen_of_cut` supplies exactly
this disjunction. Establishing a cut or otherwise classifying geometries
with both distance graphs connected remains a separate obligation.

## Why the two-sheet map splits

Use the ten two-element subsets of the five chart colors as vertices.
The fifteen Petersen edges join disjoint subsets. A vertex of each of
the two sheets over a subset is a transversal line. A lifted edge is its
pair of incident transversal lines, viewed as a point. Its color is the
unique center omitted by both base labels.

Name the lifted edges by the ranks in `mates.md`. The first endpoint
has sheet i and the second has sheet i + w(a,r), in Z/2. Change the
sheet origins by the voltage sums from {0,1} along the nine tree edges
of colors 0 and 1 together with rank 0 of each other color. The only
remaining bits are the voltages at ranks 1 and 2 of colors 2, 3 and 4.

For fixed color a and distinct ranks r,s, consider the paths of three
successive intersections from rank r to rank s with colors a,b,d,a
and a,b,d distinct. Four choices of (b,d) have the required landing.
If any two such paths reach different sheets, no lift of rank r can
be paired with a lift of rank s. This follows from the square axiom
applied to a putative mate edge and a path ending on that mate.
If both alternatives s fail, rank r is forced to pair its own lifts.
Two adjacent base edges cannot both be forced in this way, since their
two intersection lifts together with the two mate pairs form a square.

The seven tests use adjacent pairs (color,rank) as follows.

| First | Second |
| --- | --- |
| (0,0) | (1,0) |
| (2,1) | (3,2) |
| (2,2) | (3,1) |
| (0,1) | (3,0) |
| (2,2) | (4,1) |
| (2,1) | (4,2) |
| (2,0) | (3,0) |

Each test requires at least one endpoint to have at least one consistent
alternative landing rank. On the six residual bits, the kernel computes
all seven tests and derives that every bit is zero. No lift enumeration
is imported into this proof.

## Reading the model witnesses

The rank assignment determines a function f on the three ranks of
each color. The 35 point codes are the five centers and thirty tuples
(a,r,i). The 35 line codes are the twenty label-sheet pairs and fifteen
center lines (a,r) that contain center a and the two points (a,r,0)
and (a,f(a,r),1). Existence of the latter lines uses the no-six-cycle
lemma. Distinct ranks cannot share a center line because same-sheet
mates are forbidden. Transversals contain no centers.

The table for each of the eighteen rank assignments maps the model
indices to codes. Each table is checked independently for injectivity
and for all three required neighbors at each row. Injective decoding
gives two self-injections of the finite type Fin 35, hence genuine
permutations. In particular the model check does not weaken the target
to existence of maps that may identify vertices.

The tables were reindexed from the witnesses in `lift-census.json`.
The kernel uses only the explicit terms in Lean. The correctness of
the JavaScript search and the completeness of its enumeration are
unneeded for the conditional theorem.

## Verification

All split coordinates, rank restrictions, table checks and decoding
lemmas passed Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
in [run 48466329937](https://github.com/tharunekam/math-work/actions/runs/48466329937/job/148879181684),
git commit `fc511ff4d2e739f9de7430cf92a9c69660d4c0c6`. The final
axiom reports for both orientations list only propext, Classical.choice
and Quot.sound. Individual checked module receipts are in
`verification/session-a615/checked-maxroot/`.

For the single-file conditional H2, run
`python3 verification/session-a615/petersen/assemble.py`.
It assembles the existing sources with the necessary parts of
Normal35 and removes extraneous search modules and diagnostics.
`ClassifierPetersenConnectedTarget.lean` gives the precise residual
hypothesis. This is a conditional research target.
