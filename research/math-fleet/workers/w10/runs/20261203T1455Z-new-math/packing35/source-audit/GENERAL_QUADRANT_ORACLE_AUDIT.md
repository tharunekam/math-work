# Independent review of the general exact-quadrant oracle

## Exact mathematical subproblem

For a chosen 17-by-17 quadrant q, the oracle includes all 252 interface tile
placements meeting q and all 900 legal V placements wholly inside q. These
two classes are disjoint and together contain every legal board tile meeting q.
Each of its 289 cells has exactly one selected covering tile or its genuine
hole variable. The only private variables are the 900 internal placements.

The complete assumptions fix all 252 interface-tile values and all 289 actual
hole values, including both true and false literals. No pattern flag, hole
counter, global total, other quadrant condition, signed score, or symmetry
normalization appears in the oracle CNF.

An independent construction checks each cell's covering alternatives directly
from five-cell coordinates, reconstructs every at-least-one and pairwise
at-most-one clause, and compares the result exactly with each oracle's CNF.
It also verifies that the private variables are above the master variable
range and that every core assumption belongs to the shared tile/hole set.

## Soundness of rejection and core signs

Any physical full-board packing respecting the assumed interface and hole
values restricts to a satisfying assignment of this quadrant exact-cover
problem. The interface part is already selected by the full packing, and its
wholly internal tiles are legal private choices. Thus an UNSAT assumption core
rules out that conjunction in every physical packing, at any hole budget.
The negation of the core is a necessary semantic clause without a three-hole
guard.

Both signs matter. A negative tile assumption states that a particular crossing
tile is absent; its negation is a positive tile literal in the learned clause.
A negative hole assumption requires that cell to be covered; its negation is
a positive hole literal. Neither class may be dropped merely because it is
negative in the assumptions. The control script verifies exact signed subset
relations, checks that the learned clause is precisely the negated accepted
core, and checks that the current semantic assignment falsifies every learned
literal.

The primary CaDiCaL query and the separate bounded MiniSat replay must both
report UNSAT before a negative control is accepted. An UNKNOWN replay is not
a justified cut. These solver checks are not LRAT or Lean kernel certificates.

## Soundness of SAT answers and composition

The oracle only imposes collisions inside q. This is sufficient for its role:
the parent interface model checks mutual disjointness of complete interface
footprints, while a private tile lies wholly within q. Consequently an internal
tile cannot create a new collision outside q. The independent controls verify
the returned private tiles using their complete footprints together with all
selected interface tiles, and confirm exact coverage of q minus its holes.

Four SAT answers for one common complete interface assignment can be composed
by taking the interface tiles once and the four sets of internal tiles. The
four private regions are disjoint. The compose method then checks every actual
five-cell footprint across the entire board, tile distinctness, full coverage,
and exact equality with the declared global hole set. The control script
independently repeats those physical checks on the returned composed tile list.

## Controls

`check_general_quadrant_oracle.py` performs bounded local queries only:

- All four quadrants of each of the two published 241-tile boards; both returned
  collections are composed with `expected_holes=20` and checked geometrically.
- Each of the four published two-hole open-corner controls in all four reflected
  quadrants, for sixteen SAT controls.
- All four quadrants of the initial bad interface and of component-clean
  candidate 226, retaining actual per-quadrant results. A candidate is rejected
  only if at least one quadrant has an independently replayed UNSAT core.

The controls deliberately use the 15-hole master's semantic variable map
while accepting the two 20-hole physical boards. This confirms that the
oracle subproblems do not silently inherit the master's exact budget. The
20-hole boards are not claimed to satisfy the 15-hole master CNF.

Receipts and returned geometry are saved in
`source-audit/general-quadrant-oracle-controls.json`. The oracle source is read
only, and the script verifies its source hash is unchanged after checking.
No unconstrained master search is launched and no full-root solution is claimed.
