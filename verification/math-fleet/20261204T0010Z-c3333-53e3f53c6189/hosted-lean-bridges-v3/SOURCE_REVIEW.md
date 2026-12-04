# Source and runtime review — bridge packet V3

This packet responds to actual compiler diagnostics from hosted bridge V2 run
47255646826. It preserves the twelve-module, 189-report inventory and changes four
sources through separately frozen repair packets. No corrected source has been
compiled locally. Prior source review is not represented as kernel evidence.

## Source repairs

### ConcreteCatalog35Review — source packet V3

Both failing injectivity proofs now first establish equality of the `Fin 4`
quadrant tags. Equal tag cases close by reflexivity; unequal tags use the same
range contradiction as the earlier proof. The outer equal-code hypothesis is
retained, quadrant value equality is explicit, and successive arithmetic goals
recover row, column, and orientation digits. Nested `Prod.ext` and `Fin.ext`
construct the requested equality. Coordinate variables remain symbolic.

The source preparer and `lean_packet_v2` read the two actual bodies. The nested
products match the declared types; all eleven theorem headers, definitions,
imports, report commands, and saved numeric constants remain identical. The
actual bounded Lean run is still required to validate tactic execution.

### CounterGates35Review — source packet V2

The pinned standard-library statements were read directly. `CNF.eval` computes
`Array.all` over clauses, and `Array.all_toList` equates list evaluation to array
evaluation. Reversing that theorem exposes `List.all`; unfolding `Clause.eval`
exposes list-any evaluation. The original finite Boolean case checks then have
computable expressions to reduce. Arithmetic proofs explicitly substitute the
sum/carry equalities and compute only the four or eight input cases.

Root prepared this repair. Both `lean_packet_v2` and `direct_rup_witnesses`
reviewed the exact orientation and scope of the rewriting step and found no
concrete blocker. All six theorem headers, definitions, clause literals, imports,
and report commands are unchanged. This remains static review.

### PhysicalSymmetry35Review — source packet V2

The first actual residual goal was
`(flipRow (flipRow r), c) = (r, c)`. The repair exposes that equality and applies
`congrArg` to the explicit proof `flipRow_involutive r`. The second residual goal
was a corner-budget tuple containing `!false` and `!true`. The existing rewriting
step is retained, followed by `rfl` on any remaining goal.

Root reviewed the exact two-body diff and found the residual goals addressed
directly. The packet checker enforces those exact substitutions and all 37
unchanged theorem headers, definitions, imports, and report commands. Original
finite geometry controls remain preserved under their original source hash;
they are not rerun or represented as a new kernel receipt.

### BudgetNormalization35Review — source packet V2

The failing derived `Fintype D4` instance is replaced by a computable explicit
instance whose elements are `allSymmetries.toFinset`. Completeness follows by
converting list membership and checking the eight constructors. The symmetry
list, action table, budgets, representative tables, all 42 theorem headers and
bodies, and axiom-print inventory remain unchanged. The generated instance
implementation is the intentional difference.

Root reviewed the exact instance diff. The large ordinary-`decide` enumeration
and the pattern module's finite tables have still not been reached by a
successful source pass; their resource consumption remains a compiler gate.
The source-local options and hosted wall-clock limits are unchanged.

## Dependency closure and evidence

The order remains Geometry35, Sinz35, Encoding35, Component35Review,
Projection35Review, RegionEncoding35Review, ConcreteCatalog35Review,
CounterGates35Review, PhysicalSymmetry35Review, BudgetNormalization35Review,
PhysicalBudgetNormalization35Review, PatternNormalization35Review. The first six
compiled in the exact V2 run and yielded all 53 expected allowed-axiom reports in
the partial audit. The latter two were skipped because their physical and budget
dependencies failed; their source bytes have not changed.

The genuine V2 raw receipt has SHA-256
`140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e` and is 101,923
bytes. Its request, source map, pins, commit, twelve ledger rows, four real compiler
failures, two explicit skip rows, partial-audit scope, and false overall result
are checked. Root's artifact-integrity report records exact matching source,
object, and log hashes for the downloaded artifact. The packet includes that
report and corrected audit identity, not a new execution or acceptance claim.

## Runtime preservation

Static validation reconstructs the entire V3 driver from the frozen V2 driver by
exactly four source-hash substitutions, `PACKET_REVISION = 2` to `3`, and the
matching request-validation error label. Any other difference is rejected.
`compile_one`, `skipped_module`, `module_results`, `compile_helpers`, `audit_source`,
and `summarize` are also compared byte-for-byte with V2.

The complete twelve-source and 189-report gate, source hashes, strict allowed
axioms, imported dependency requirements, explicit false rows, all-modules audit
scope, and nonzero incomplete execution outcome are unchanged. The 1,320-second
source deadline and 180-second audit reserve remain within the original
1,500-second absolute deadline. Original source authentication names Geometry35,
Sinz35, and Encoding35 explicitly.

The shell and finalizer remain byte-identical. Workflow changes are limited to
the V3 packet prefix in exact trigger paths, environment, and sparse checkout.
The branch, workflow filename, permissions, action pins, resource limits,
concurrency policy, and always-upload step remain unchanged. Console receipt
Base64, SHA-256, and length continue to describe the same emitted bytes, including
false fallback receipts, with a 512 KiB cap and preserved failure outcome.

## Review and control boundaries

V2's five scheduler controls, two receipt-console controls, and V4's six finalizer
controls are retained with their genuine original bindings. They are not rerun
or relabeled as V3 executions. Function identity and the actual V2 failed run
provide the runtime continuity evidence; the new static check validates all
source and request changes.

The independent final review occurs after the manifest is sealed and is recorded
outside this frozen packet. No speculative compiler run, solver work, network
request, Git mutation, official checker execution, or launch occurs here.

The six new modules still represent 136 unaccepted reports pending the next real
hosted run. Geometric admissibility, concrete catalog semantics where retained,
full saved CNF correspondence, counter-network extension, finite refutations, and
the official root theorem retain their existing obligations. No acceptance
predicate or theorem hypothesis is weakened by this packet.
