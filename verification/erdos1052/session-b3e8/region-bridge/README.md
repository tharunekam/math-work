# Conditional regional H3 bridge gate

Session: `sess-20261214-0606-b3e8`.

This is a source-only gate packet pending actual GitHub Actions execution. It
supplies no concrete row closures, creates no canonical reduction, and does not
assert a complete H3 proof or a stock-checker verdict.

The gate starts with the exact 485,623-byte `H3ConditionalSuffixB3e8` prefix that
passed strict compilation, separate kernel replay, and its original conditional
type and literal-table contracts in run `49244597884`, from commit
`ab2c89cdaefefead0c0eb674a718757d1d0bbbfa`. Its Git blob is
`b352d97aa02d75ed5c4022551438035499c3a7bb`. This gate does not regenerate, prune,
or rewrite the prefix.

`RegionBridgeB3e8.lean` is a byte-identical copy of the owned source
`lemmas/E1052SessionB3e8/RegionBridge.lean`, Git blob
`610f58cae0e82af432fadf4b4262845656d07f88`. Its namespace is unchanged. The flat
module filename lets the existing verified compile/replay driver remain intact.

`build_guard.py` constructs six independent type contracts from the exact pinned
canonical parent, including a definitional equality with the original H3 body.
The two regional mathematical conclusions retain that complete original body
and insert only `region w →` after its four natural-number binders. Other guards
expand the regional rejection premise, the pointwise row-cover premise, and the
regional row-to-rejections implication. The source builder supplies no proofs of
concrete search closure.

The real gate must freshly compile and separately kernel-replay these modules,
in order:

1. `H3ConditionalSuffixB3e8`
2. `RegionBridgeB3e8`
3. `RegionBridgeTypeGuardB3e8`

Sixteen exact-position named diagnostic reports are required: the five original
prefix reports, all five regional declarations (including the predicate
definition), and six independent guard theorems. Only `propext`,
`Classical.choice`, and `Quot.sound` are allowed. Every other diagnostic, standard
error, nonzero exit, missing replay marker, or missing/changed object fails the
gate.

The driver derives from actually successful base driver
`534a46e45bcab40a9ec9b314ae993fbe7c36b696`. Seventeen control functions and the
per-module strict compile/kernel/audit loop are byte-identical. It preserves
Lean 4.33.1 and all recorded upstream/formal-conjectures/Mathlib pins, synchronous
single-threaded elaboration, warning-as-error behavior, separate kernel checks,
and 1,200-second proof-command bounds. Mathlib modules use the documented
original no-`-M` policy. Host memory is read solely for receipts; no host resource
configuration changes occur.

The isolated workflow responds only to pushes on the shared problem branch
changing its exact owned package or workflow paths. It verifies the event commit
and every package/workflow blob before using it, compares the prefix against a
separate immutable checkout, authenticates canonical sources and dependencies,
and records exact source, command, raw-stream, binary, and native-object hashes.
All sources and receipts are retained as artifacts. Bounded numbered log chunks
also carry exact text, including the proof modules and canonical Lean sources;
every recorded stream is rechecked before export. Transport does not manufacture
or change a proof verdict, and artifacts remain available on failure.

`prepare_gate.py` reproduces the derivative from the locally authenticated base
receipt. `review_gate.py` performs Python AST, source/pin, exact control-diff,
guard-generation, negative mutation, workflow-isolation, and UTF-8/hash transport
fixture checks. Neither script invokes Lean, dispatches a workflow, computes a
row proof, or updates a Git ref. Actual regional acceptance remains pending.
