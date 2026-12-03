# Unrestricted size-33 A214294 case

This is a separate finite case within the already claimed A214294 research
target. The first run uses one isolated PySAT CaDiCaL 3.0.0 instance with a
300-second wall bound. It assumes no corner catalog, symmetry restriction,
signed-stripe equation, or fixed hole.

**First result: UNKNOWN.** The supervisor stopped its owned worker after
300.017 seconds. The final completed limited call recorded 2,550,381
conflicts, 6,900,763 decisions, and 1,035,624,288 propagations. There is no SAT
witness, UNSAT result, or proof certificate. `result.json` has SHA-256
`fc416c8d4bd641c50e58b2dab53f3771844ea00c8d9695ee86b0911392abdd2a`.
An independent agent reproduced the exact CNF hash and reviewed the geometry,
counter threshold, and witness checker without finding an issue.

## Mathematical target

The proposed formula gives `(33^2 - 12) / 5 = 215`. A packing with at least
215 V-pentominoes has at most `1089 - 5*215 = 14` holes. Conversely, a
disjoint packing with at most fourteen holes contains at least 215 tiles.
Selecting 215 tiles from any larger such packing leaves exactly fourteen
holes and preserves containment and pairwise disjointness.

An independently certified UNSAT result for this model would prove
`a 33 ≤ 214` and disprove the formula. A verified packing of exactly 215 tiles
would give a matching construction at this one input, without proving the
whole conjecture. A packing of at least 216 tiles would itself refute the
claimed value. Full and normalized witness lists are both retained if SAT.

## Exact geometry and CNF

`model.py` enumerates all anchors `(i,j)` with `0 ≤ i,j ≤ 30` and all
orientations `(a,b)` in `{0,1}²`: exactly `31*31*4 = 3844` placements. The
cell set is the union of `(i+2*a,j+k)` and `(i+k,j+2*b)` for `k=0,1,2`,
matching the official `vCells` definition. Generation checks that each set
has five cells, stays inside the board, and differs from every other slot.

Each of the 1,089 cells receives one hole variable. A positive coverage
clause contains that hole variable and every placement containing the cell.
All negative pairs among those variables enforce exactly one cover. Hence
true tile variables form a legal disjoint packing, and true hole variables
are exactly its uncovered cells. Every legal packing extends to these
physical clauses by choosing precisely its actual holes.

The balanced unary totalizer is copied unchanged from the root research
module, with source-class AST equality checked before solving. Its threshold
outputs express whether a subtree contains at least one, two, ..., fifteen
holes. Forward merge clauses propagate the sum of lower bounds; reverse
clauses propagate upper bounds; monotonicity clauses order the thresholds.
Truncating at fifteen preserves each of those threshold predicates. The
negative unit clause for the fifteenth root threshold enforces at most
fourteen holes. No lower hole bound is required.

The generated instance has 10,235 variables and 237,354 clauses, including
191,179 physical clauses. Its 3,439,604-byte DIMACS file is stored at
`/tmp/w10-180210011b6a-packing/size33/unrestricted33-le14.cnf` with SHA-256
`fe6ab12e9b72ede8d1a9019ffd97ca57d873aec43795832bedc2e34b3505e611`.

## Verification and receipts

`verify_witness.py` does not import the CNF generator. It reconstructs every
selected placement from the official coordinate formula, checks legal
anchors and orientations, checks all cell multiplicities, verifies the
entire board/covered/holes partition and area identity, compares the actual
holes to the Boolean model, and evaluates every generated CNF clause. Any
SAT result is also reduced to a 215-tile witness and checked again.

`input.json` records source, native extension, and CNF hashes. `progress.json`
records the last completed conflict-limited call. `result.json` is written
by the supervisor even when its owned worker reaches the wall bound. A timeout
is explicitly `UNKNOWN`; solver-reported UNSAT without an independently
checked certificate is not described as a completed mathematical result.
This first exploratory run does not request a proof trace.
