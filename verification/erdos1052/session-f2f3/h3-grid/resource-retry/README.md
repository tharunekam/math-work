# One-cell H3 resource retry

Operator: `sess-20261211-2242-f2f3`. Ownership extension:
`6a2038f8007f63bf2f71db88bef2e125ab84c65d`.

This independently receipted pilot retries only packet row **539**,
`ordinary-334-12113`, from source commit
`61fa3e91347285df3e135ed9ecc204f34b9a0f56`. Original ced9 source,
certificate, and assembly credit are retained. The full 842-row manifest,
all source bytes, the original full request, and the authenticated Lean
installer remain unchanged.

The new driver fixes the Lean heap budget at **5000 MiB** and the separately
sampled RSS budget at **5500 MiB**. It keeps the original one-thread,
50 ms sampling, 300-second command, and 2700-second job gates. No further row
or resource escalation is possible without a new reviewed change. Only
`PureNumericDefault`, the selected cell, and the exact generated guard are
compiled and replayed; the other 841 rows have their source identities checked
but their proofs are not rerun.

The 5000 MiB heap flag applies to the two Lean compilation commands. The
unchanged `leanchecker -v` commands use the 5500 MiB RSS guard, and their
command records explicitly show no applied Lean heap flag.

`selection.json` binds the literal certificate and source entry to the
preserved original failure archive. That archive records an explicit RSS-guard
termination, not an operating-system OOM or a mathematical counterexample.
The old failed row remains immutable. A successful retry would be a separate
finite-cell receipt, with `stock_verdict: null`; it would not prove the whole
H3 assembly or claim an official OMA verdict.

## Review and activation

`launch.json` is initially **disabled**. Parent publication and review occur
before a separate activation commit changes only its `enabled` field to
`true`. It pins the complete new driver, selection plan, original request,
and installer. The workflow watches only its own path and this launch file,
uses `contents: read`, and has its own non-cancelling concurrency group.
There is one matrix entry and one block.

Inert local preflight commands (no Lean proof processes):

```sh
python3 -I verification/erdos1052/session-f2f3/h3-grid/resource-retry/check.py configure --request verification/erdos1052/session-f2f3/h3-grid/resource-retry/request.json
python3 -I verification/erdos1052/session-f2f3/h3-grid/resource-retry/check.py plan --request verification/erdos1052/session-f2f3/h3-grid/resource-retry/request.json --input verification/erdos1052/session-f2f3/h3-grid/local-inputs
```

Before any proof process, the job retains actual `/proc/meminfo`, current
cgroup memory limits/usage/events, CPU count, OS/architecture, and the fixed
resource policy. It requires measured available capacity of the RSS budget
plus 512 MiB of host headroom. It never dumps the full environment. If this
capacity gate fails, proof compilation does not start, and the diagnostics
still upload. A post-block snapshot preserves memory-event changes.

The block archive contains the original full manifest, retry inputs, preserved
old failure archive, host snapshots, exact compiler identity, command lines,
raw logs, sampled peaks, named axiom reports, selected source/native objects,
and hashes. Acceptance keeps the original strict compile, exact packed-test
type guard, approved axiom allowlist, and both independent `leanchecker`
replays. The new state binds the resource policy and selection hash, so an
old result cannot be resumed under the new budget.
