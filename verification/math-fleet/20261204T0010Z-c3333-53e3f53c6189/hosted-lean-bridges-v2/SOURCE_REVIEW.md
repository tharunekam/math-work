# Source and runtime review for hosted bridge packet v2

## Evidence boundary

This is a new, unlaunched hosted request. The actual previous V4 receipt proves
compilation and allowed axiom reports only for its exact ten sources and 69
declarations. The six retained dependencies in this packet are byte-identical
to six of those sources. All six additional modules still require successful compilation in a real Lean
run. Bridge V1 attempted ConcreteCatalog and failed; this packet contains its separately frozen correction. Static reviews and executable finite audits are not kernel receipts.

The compilation path and base pins are inherited from the successful V4 job.
The sources are copied unchanged from frozen packets, including ConcreteCatalog V2. Only its five observed proof-script failures were repaired; no theorem statement, definition, certificate premise, placeholder or axiom was changed.

## Retained dependency slice — 53 reports

`Geometry35`, `Sinz35`, and `Encoding35` provide the official whole-footprint
packing definitions, geometry/projection facts, prefix-counter facts and
generic physical CNF interpretation. `Component35Review`, `Projection35Review`
and `RegionEncoding35Review` provide conditional component/catalog arguments,
actual full-footprint region coverage, and generic region core-clause
satisfaction. Their stated finite-bound, closure, catalog, separator and
injective-relabel hypotheses remain intact.

Their actual V4 compile times totaled about 21 seconds. This is evidence about
the previous exact run, not a timing guarantee for the new job.

## New module scope — 136 reports

### ConcreteCatalog35Review — 11

The exact failure receipt from run 47252792334 reports `dsimp` made no progress
at the two `mem_shape` tuple proofs and three `omega` failures in private-ID
numbering proofs. V2 removes only the two redundant simplification steps and
uses `fin_cases q <;> fin_cases q'` to expose the 16 constant quadrant-offset
cases before the existing simplification/arithmetic steps. All coordinate
digits remain symbolic. The eleven statement headers, definitions and import
are identical to V1. Static review found no concrete repair blocker; the
replacement source has not been compiled locally.

The concrete slot order covers every legal whole footprint. A structural
no-cross-span argument splits a tile meeting a quadrant into a shared cross
tile or an internal quadrant tile. This supplies concrete catalog completeness
and injectivity for the generic region encoding. Separate arithmetic proofs
cover the explicit internal-tile and hole numbering classes. It does not prove
the full saved CNF or all cross-class/global numeric relabel obligations.

An independent finite source audit matched 204,092 concrete core clauses and
427,508 literal occurrences against the saved complete CNF. That is external
correspondence evidence; the forthcoming Lean compilation will check the
structural theorem bodies themselves.

### CounterGates35Review — 6

The seven half-adder and fourteen full-adder clauses are interpreted as actual
`Std.Sat.CNF` values over finite variable types. Finite cases establish the
Boolean sum/carry meanings, arithmetic value equations, and a satisfying
extension for every primitive input tuple. Static inspection found no concrete
blocker in the finite-vector valuations or theorem applications.

These are primitive gates. Signed/duplicated literal wiring, auxiliary
freshness, weighted reduction, exact-sum units and physical stripe balances
remain separate. The external counter-network packet supplies computational
checks and an argument; it has no Lean module and must never be counted as
kernel checked by this job.

### PhysicalSymmetry35Review — 37

Transpose and row reflection map actual full V footprints to legal footprints,
preserve pairwise disjointness, tile count, covered cells, actual holes and
corner budgets. The specialized physical endpoints assume only
`IsPacking 35 F`. Reflection extends by identity outside the board so the
coordinate map is a global involution; on the board it is `(34-r,c)`.

The actual tuple convention is `(NW,NE,SW,SE)`. Transpose acts by `(0,2,1,3)`,
row reflection by `(2,3,0,1)`, and row reflection after transpose by `(1,3,0,2)`.
No geometric admissibility lower bound is asserted. Root and an independent
source reviewer found no concrete blocker. The finite audit checks all 4,356
legal footprints and the complete 128,124-edge overlap graph, not Lean
elaboration.

### BudgetNormalization35Review — 42

This separate finite theorem uses the explicit natural-number admissibility
predicate: coordinate lower bounds, adjacent-pair lower bounds and total
corner bounds. It derives finite coordinate bounds, enumerates exactly 207
directed tuples, and normalizes them to 40 D4 representatives with explicit
witnesses. Structural composition/inverse theorems use the agreed source
corner permutation convention.

The highest runtime uncertainty is ordinary `decide` for
`enumeration_complete` over `Fin 10` to the fourth power, followed by other
finite normalization equalities. Source-local settings are recursion depth
100,000 and 20,000,000 heartbeats. The new per-module cap and shared module
deadline remain effective regardless of these source-local settings. A finite
external table audit cannot substitute for the Lean run.

### PhysicalBudgetNormalization35Review — 16

All eight finite D4 constructors are implemented by compositions of physical
transpose and row reflection. The module proves physical packing and actual
tile/hole counts are preserved and relates actual corner counts to the finite
action. It then chooses the finite normalizing symmetry to produce a physical
forty-case representative.

The main reduction explicitly assumes both `IsPacking 35 F` and admissibility
of its actual corner counts. Its exact-fifteen-hole corollary additionally
assumes that actual hole count. The finite arithmetic expression
`15 - total budget` is not identified with a physical cross count. Independent
read-only review found the eight transformation words, tuple rewrites,
definitional endpoints and witness order consistent; Lean remains required.

### PatternNormalization35Review — 24

The literal tables retain 658 three-hole NW patterns and each original index
from the 662-row source catalog. Ordinary `decide` is requested for bounds,
three-cell cardinalities, exact transpose images, a fixed-point-free index
involution, and 329 representative indices. The representatives are selected
by the lower saved flag, yielding exactly `1151,1153,...,1807`.

The physical theorem retains `IsPacking 35 F`, corner counts `(3,3,3,3)`, and
exact actual NW catalog membership. It chooses `F` or its whole-board transpose
while preserving actual counts and obtaining a representative pattern. It
does not assume an invariant packing. The final positive-clause result uses
explicit propositional physical flag meanings, not a complete `Std.Sat`
auxiliary assignment.

The actual Lean constants were independently parsed and matched to the source
catalog, the exact saved interface transpose map and the actual final
329-literal complete-CNF line byte for byte. Another reviewer read all proof
bodies and found no concrete API/type or mathematical blocker. The ordinary
finite reductions and dependent array indexing still require real Lean
elaboration; the same source-local 20-million-heartbeat/100,000-recursion
settings apply.

## Actual failed evidence

The raw failure receipt is exactly 27,010 bytes with SHA-256
`546291bbfb8bf779e4a6c478c0b67fd99a6af5dbae9a1931ac50915b72e39996`.
Its evidence head is `35220c9273e885bfc4b464d3c82ddd8a871c9ae4`. Source hashes,
request hash and pins match frozen hosted bridge V1. It explicitly reports
false compile/axiom/helper success and six completed dependency modules. No
unattempted module is treated as compiled. Its original false outcome is
preserved rather than replaced by the correction's preparation status.

## Driver delta and bounded execution

The original runtime shell and finalizer block are byte-identical to V4.
`compile_one`, compiler flags, fresh-object checks, process-group termination,
disk monitoring, message parsing, runtime source bindings, checker integrity
checks and the strict allowed-axiom policy are unchanged.

The explicit original module list is now exactly `Geometry35`, `Sinz35`, and
`Encoding35`. This replaces a positional first-five assumption that would
incorrectly try to authenticate locally prepared Component/Projection modules
as original worker sources. Request and receipt metadata identify
`packet_kind = hosted_lean_bridges`, revision 2, twelve modules, 189 total
reports, 53 dependency reports and 136 new reports.

The total compile ceiling remains 1,500 seconds. The source loop receives a
deadline 180 seconds earlier so the final audit has a reserved interval;
all module caps remain subordinate to that earlier deadline. The source loop
now continues independent modules after a compiler failure. Actual full/local
imports are pinned and checked before execution. Failed imports propagate as
explicit false skip rows, while deadline and disk skips also receive false
rows without starting a process. The loop yields all twelve ordered records.

The final audit is restricted to successfully compiled modules. Its exact
module/theorem subset and `all_modules`, `successful_modules_only`, or `none`
scope are stored in the ledger. Any source failure makes compile_helpers exit
nonzero even when the partial audit succeeds. The receipt's success predicate
still requires all twelve source records and all 189 distinct allowed reports;
it additionally requires the full audit scope and exact complete audit name
lists. Diagnostic partial reports can never become whole-request acceptance.

The workflow retains read-only repository permission, four pinned checkouts,
no persisted credentials, exact same-branch guard, and an always-upload step.
Only the new exact packet/workflow paths trigger this new job. The old V4
workflow remains untouched. The default shell and action bounds still sum to
76 minutes inside the 80-minute job bound.

## Offline validation and remaining gates

Preparation checks exact source hashes and sizes, theorem inventories,
topological imports, generated audit imports, namespace-resolved axiom-print
targets, reference hashes, source policy, JSON/Python/shell/YAML syntax, exact
workflow guard paths and preserved runtime components. The actual prior V4
receipt is independently validated against its old frozen request.

Five labeled scheduler-only controls exercise an independent failure, dependency skips, deadline exhaustion and disk reserve. They call no Lean process and create no proof receipt. Two false-receipt controls exercise the actual new workflow finalizer with
missing checkout and with the new prepared driver's empty results. Both emit
one byte-exact Base64 receipt and preserve nonzero exit status. Other finalizer
failure paths were already checked in V4, and their block is unchanged.

No local Lean execution, network request, Git write, hosted launch, official
checker run or publication occurs during preparation. The launch packet and
all isolated source packets remain immutable. A real new hosted receipt and
its full exact 189-report audit are required before any new module is described
as compiled. Full target obligations remain separate even if that run succeeds.
