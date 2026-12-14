# Exact original H3 row 678 verification

Session: sess-20261214-0558-9464.
Claim: h3_sixholes3593_row678_stream_9464 at
86482ed4a58dd5f1f0e4da50f2a71788e78d0373.

This gate targets exactly packet row 678: sixHoles, base 3593, original index 8.
The immutable preparation at0df381f3b37c1bebd901c2af562a7a3d065e7cc1 was inert;
the coordinator reviewed it and enabled the dedicated workflow. The actual
committed launch.json controls activation.
The initial candidate is uncompiled. No new finite acceptance is claimed until a
real successful receipt establishes all three original contracts.

## Exact scope and inputs

The immutable claim.json binds the original complete certificate and failed run
evidence. The original CellSixHoles3593.lean source is retained, checked against its
Git blob and SHA256, and preserved in inputs as a read-only reference. It is not
compiled by this gate.

The six generic source modules are fixed to their successfully compiled and
kernel-replayed bytes from run 49230261260 at
33879a6cd8262e6941399aeb0b0764ffd2a3d598. This verifier reuses the executed generic
harness, adding only row scope, claim/reference binding, the row module, and exact
row contracts. It edits none of those generic sources.

The new module E1052Session9464.Row678.Final keeps the original position,
acceptance, and semantic-closure statements. Its separate streamAccepted theorem
uses decide +kernel on testStream; accepted transfers that result through the
proved universal literal test_stream_eq. The exact original certificate appears
in all required positions. The original option scopes remain maxRecDepth 100000
and maxHeartbeats 30000000.

Contract.lean independently states:
- WitegRejectedCover.sixHoleRows[8]? = some 3593 and the exact original certificate
  at WitegNumericInstructions.sixHolesCells[8]?;
- the original WitegNumericInstructions.test .sixHoles 3593 certificate = true;
- (WitegForest.searchMode 3593 53 .sixHoles).unresolved = 0.

The actual Lean file uses explicit spaces, complete literals, and fully qualified
names. It supplies the candidate position, accepted, and closed theorems directly
at these types. Seven named allowed-axiom reports are required: position,
streamAccepted, accepted, closed, and the three independent bounds. The additional
streamAccepted report supplements the six candidate/guard reports.

## Eight-module native gate

PureNumericDefault, the five accepted streaming helper modules, Row678.Final, and
Row678Contract9464 each receive a fresh strict compile and independent replay:

```
lean -j1 -M2800 -s65536 --json -DElab.async=false -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

The immutable installer and bounded-command helpers are pinned at historical
8bb9f8242ea40b4aad37bc471d86e4b1268202b0 and hashed before use. The official Lean 4.33.1
archive, actual compiler commit, and binary hashes are checked. Limits remain
2800 MiB Lean heap,3500 MiB RSS,300 seconds maximum per command,1000 seconds script
budget,20 minutes job. There is no automatic retry or escalation.

Every source is authenticated against the event-head Git tree and manifest,
preserved byte-for-byte, and checked again after execution. Source scans reject
sorry, admit, custom axioms, unsafe, native_decide, ofReduceBool, skipKernelTC, and
the inherited prohibited constructs. Allowed logical axioms remain exactly
propext, Classical.choice, and Quot.sound.

Only after all eight modules, three literal contracts, seven axiom reports, and
final input checks pass does receipt.json set success=true, row_accepted=true,
and accepted_packet_indices=[678]. Every failure keeps those acceptance fields
false or empty. whole_H3_proved stays false and stock_verdict stays null.

## Activation, results, and iteration

The reviewed prepared-workflow.yml is copied byte-for-byte to
.github/workflows/e1052-row678-9464.yml and launch.json is enabled. The launcher binds
script, manifest, contract, active workflow, and original claim hashes.

The workflow is restricted to its own active path and this owned launch.json.
It uses pinned checkout/upload actions, sparse checkouts, nonpersisted credentials,
contents:read, a dedicated concurrency group, and a failure receipt created
before checkout. It triggers no jobs for ordinary proof source commits.

Full sources, reference source, claim, command receipts, stdout/stderr, and native
objects are always retained in artifact row678-9464-RUN-ATTEMPT for 90 days.
Textual files are additionally exported through ROW6789464_EXPORT chunks with
1-based part numbers, exact byte counts, and SHA256 values. Genuine failures are
preserved for a targeted proof repair without changing the fixed resource policy.

## Limits

This preparation performed no new Lean or Python execution. A real hosted run
is required. The recorded upstream Lean/Mathlib pins are references only: these
modules use Init and no Mathlib is loaded. A successful row receipt certifies
this one exact original finite cell, not all remaining cells, H3, or an upstream
stock-check verdict.
