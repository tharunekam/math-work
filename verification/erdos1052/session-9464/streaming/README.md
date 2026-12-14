# Exact streaming verification harness

Session: sess-20261214-0558-9464.

This prepared gate checks the claimed shortRaw_stream_eq_9464, stream_action_eq_9464,
and stream_test_eq_9464 helpers. All five candidate modules remain uncompiled until
a real hosted run produces a successful receipt. This gate accepts no finite H3
row and produces no upstream stock verdict.

## Inputs and literal contracts

The manifest pins the unchanged PureNumericDefault.lean source from immutable
61fa3e91347285df3e135ed9ecc204f34b9a0f56 and the five owned helper files by exact
UTF-8 byte length, SHA256, and Git blob. Every input must also be a regular file
matching the actual event-head Git tree. Sources are copied into a fresh native
directory, with the lemmas/ prefix removed from helper module paths.

Contract.lean separately states the complete universal equalities for shortRaw,
action, and the original numeric test. It supplies each candidate theorem directly
at that literal type and prints named axiom reports for all three candidates and
all three contracts. The only allowed logical axioms are propext, Classical.choice,
and Quot.sound. The gate scans comment-stripped sources for forbidden constructs.

## Native gate

The immutable historical checkout is 8bb9f8242ea40b4aad37bc471d86e4b1268202b0.
The original installer and check.py helper bytes are checked before execution.
Only bounded, clean_comments, axiom_reports, host_environment, and save support
are reused; the old batch solver is never dispatched. Runtime resource globals
are explicitly set to this gate's lower policy without editing the helper file.

The installer verifies the official Lean 4.33.1 archive SHA256 and compiler
commit. The receipt checks its actual binary hashes and version. Each of the
original source, five helper modules, and independent contract is compiled with:

```
lean -j1 -M2800 -s65536 --json -DElab.async=false -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

The fixed RSS ceiling is 3500 MiB, the per-command timeout is at most 300 seconds,
and the script budget is 1000 seconds within a 20-minute job. No automatic memory
escalation or retry occurs. Compiler JSON must contain only information messages;
the native replay must print its module marker. The final contracts must also
supply all six named, allowed-axiom reports.

All commands retain exit status, timing, memory flags, and full stdout/stderr,
including failures. Before and after source hashes, source copies, native objects,
and binary hashes are preserved. A failure receipt exists before checkout and
success remains false on exceptions. Workflow cleanup steps export text receipts
as STREAM9464_EXPORT base64 chunks with per-file byte counts and SHA256, and
upload the complete result directory, including native objects, for 90 days.

## Activation and iteration

The frozen preparation at058f25b58d9b3465681849648efb5bb85671e814 was inert.
The coordinator reviewed all source and contracts, added scoped sparse checkouts,
copied the prepared workflow byte-for-byte to .github/workflows/e1052-streaming-9464.yml,
and enabled the launcher. The actual committed launch.json is the activation state.
All verification policy, script, manifest and contract bytes remain as reviewed. The launcher binds exact script, manifest,
contract, and workflow hashes. The workflow triggers only on its own active path
or this owned launch.json, so ordinary source commits do not dispatch jobs.

For a proof fix, retain the original failure receipt, update only the owned proof
source and its manifest digest, refresh the launch hashes, then make one explicit
launcher activation commit. Preserve any concurrent shared-branch work.

## Upstream reference and limits

The recorded upstream main commit is 62fc64605898eacb8264dc57eba0692d4f820949;
its catalogue pins formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Lean 4.33.1, and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
These are reference pins. This Init-only gate does not load Mathlib, build the
upstream project, or replace its stock submission checker.

The local executor was unavailable during preparation, so neither Python syntax
execution nor Lean compilation has been claimed. The prepared source and exact
contracts require review, followed by the actual hosted gate.
