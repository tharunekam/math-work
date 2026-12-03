# Independent review: portable worker lease planner

Reviewer: `/root/github_triage`. The reviewer did not author or edit the adapter.

## Disposition

**PASS for the documented worker-only supported domain.** The frozen source
`coordinator_worker.js` has SHA256
`8092f0bc5a5ed29cf083120fa4d876b712c3f1d60ac9facb5a5d7f1b43f9f622`.
No outstanding ownership or proposal-binding defect was identified in that
scope. This review does not authorize unsupported operations or assert that a
scheduled worker has already loaded or used the adapter.

The adapter may plan `acquire`, `heartbeat`, and `finish` only when the selected
worker has no target lease and the action has no non-null target. It remains an
offline planner. A returned proposal is not ownership; authentic immutable reads,
branch-head CAS, readback, and current live-fence checks remain mandatory.

## Evidence

The independent executable harness ran **182 cases: 104 successful exact-parity
cases and 78 expected rejections. All 182 passed.** It uses the original Python
coordinator as oracle and executes the JavaScript in a fresh Node VM with no
`crypto`, `TextEncoder`, `atob`, `btoa`, or `structuredClone` globals.

The oracle is the unmodified source Git blob
`065eb9ba371c29a2939d478e430c22b78ea36a1b`, SHA256
`d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`.
The immutable GitHub-derived registry fixture is revision 61, Git blob
`394a5784efda8d6a016424dcd5fbcb0ad7554c19`, SHA256
`da8d76c85b83d81c30c36fee21e007b358fe7bb7e4241fb24b927d944fb24c1f`.
Both source and exact fixture bytes are included under `fixtures/`.

`RESULT.json` records the executed results and source hashes.
`fixtures/cases.json` and `fixtures/python-golden.json` preserve every input and
expected Python result. `js-results.json` preserves the actual adapter results.
`run_differential.py` and `run_js_cases.cjs` reproduce the comparison.

The initial direct timestamp tests assumed a Unix epoch. The documented adapter
API instead uses microseconds from Gregorian year 1; the independent harness was
corrected to that documented origin. There was no implementation change, and
all full plan/proposal timestamp comparisons already passed on the first run.

The parent independently exercised the same frozen source in actual
`functions.exec` V8. `NATIVE_V8_RESULT.json` records exact full-proposal digest
parity with Python on a later registry snapshot (proposed revision 67), including
microsecond expiry and `verifyProposal`. This reviewer inspected that evidence;
the native execution was performed by the parent, not by this reviewer.

## Ownership and mutation assessment

The source review checked each supported transition against the original
Python implementation, in addition to the differential tests:

- A fresh acquisition increments only the selected worker generation, creates
  a 90-minute worker lease, and preserves all unrelated records.
- A live overlapping run returns `busy` without a state change; the same run
  returns `already_owned` without manufacturing another generation.
- Heartbeat and finish require a live lease, matching run ID, and matching
  generation. Exact expiry is expired; stale owners cannot renew or finish a
  successor's lease.
- Target-bearing selected leases are rejected even when expired or busy.
  The adapter never clears, acquires, renews, records, or publishes a target.
- Other workers' target backlinks, worker/target generations, expiry strings,
  accepted result stages, and assignments retain the Python validation rules.
- Unsupported proof, publication, reassignment, and acceptance actions are
  rejected. Their fields cannot be smuggled into supported actions because
  action keys are whitelisted.
- Targets, evidence, assignments, and unresolved publication intent are
  preserved byte-for-byte in the proposed canonical representation relative
  to the Python oracle. No proof or publication gate is weakened.
- Valid transitions update revision/time and retain the newest 100 events.
  Input objects remain unchanged even on failures.

## Bytes, timestamps, and proposal binding

The implementation validates the exact raw Git blob before parsing. It retains
Python-compatible canonical JSON, Unicode code-point key sorting, UTF-8, SHA1
Git blob hashes, and SHA256 state hashes on the documented numeric/string
domain. Tests cover Unicode supplementary/BMP ordering, numeric-looking keys,
prototype-like data keys, control characters, and hash padding boundaries.

Time parsing and UTC normalization use BigInt microseconds. The review checked
calendar arithmetic, leap-year handling, timezone conversion, fractional
truncation, normalization boundaries, and exact-expiry comparisons. Tests
include one microsecond before/at/after expiry, six-digit existing timestamps,
timezone offsets with seconds and fractions, years 0001 and 9999, and invalid
dates or missing zones.

`verifyProposal` rebuilds the complete proposal and compares it against the
supplied snapshot's blob, canonical digest, revision, and branch head. Tests
reject changed branch heads even with unchanged CONTROL bytes, changed raw
bytes with the old blob, competing committed state, and tampering in every
material proposal section.

## Deliberate limits

This is a fail-closed subset, not an unrestricted Python replacement. It rejects
fractional/exponent JSON numeric tokens, integers outside the exact JavaScript
range, duplicate keys, lone surrogates, unsupported object types, malformed
schema structures, target-bearing selected leases, and unsupported actions.
Revision/generation overflow is rejected. Those restrictions may require a
Python-capable worker when later evidence introduces unsupported values.

No live GitHub writes or transport races were performed by this reviewer.
The adapter contains no network transport. The tests establish planner parity
and rejection behavior; they do not independently establish the GitHub
connector's CAS implementation, future scheduling, runtime availability, or
exactly-once publication.

## Reproduction

From the recovery workspace:

```sh
python coordinator-repair/review/run_differential.py
```

For another directory layout, provide explicit `--adapter`, `--python-source`,
and `--fixture` paths. A portable rerun against the preserved evidence can use
`fixtures/reference_coordination.py` and `fixtures/CONTROL.input.json` as those
last two inputs. The runner performs no remote operations.
