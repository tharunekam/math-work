# Fast q7841 diagnostics with compiler and process memory limits

This new packet checks the frozen `V51_fast` and `S01_fast` candidates. Each
contains the seven common lemmas, the two generic decision lemmas, and its exact
tree-node obligations. Every declaration receives a fixed full-type guard and a
positioned transitive axiom audit. A passing slice remains a diagnostic result;
it does not certify the full q7841 helper or the catalogue target.

## Why this packet is separate

The earlier diagnostic run accepted the seven common lemmas, then exhausted
host memory during the original S01 proof. Its telemetry walked only the main
thread's child list and omitted the Lean process launched behind Lake. The raw
log records depleted host memory, exhausted swap, and an OOM kill. The earlier
packets, receipts, and proof sources remain unchanged.

This packet starts with the frozen fast node51 candidate. Its second stage uses
the exact lower leaves and node1 extracted from the full fast candidate. Source
hashes, ordered declarations, unchanged theorem types and source provenance are
recorded in the manifest, fixed signatures, and origin file. The earlier slow
control proofs are excluded from this run.

## Resource controls and proof integrity

The canonical checker and shared helper engine remain unchanged. New telemetry
registers each launched process session and scans process parent, group,
session and start-time identities across `/proc`, including children launched
by non-main threads and reparented members of the owned session.

Candidate compilation receives a 300-second ceiling, Lean's `-M2048` memory
limit, and one Lean worker through `-j1`. Aggregate owned RSS has a ceiling of
at most 3 GiB, and available host memory at or below 2 GiB triggers termination
of the owned computation. Finite-cgroup headroom is also monitored. Sampling
runs at least once per second.

Virtual-address-space and data-segment limits are deliberately omitted. Local
controls showed that those limits can reject Lean's virtual reservations while
physical memory remains modest: the six existing direct-witness theorems
passed under `-M2048 -j1`, with zero axioms, at 1.58 GB peak RSS but 7.83 GB
virtual size. Smaller address-space caps instead failed to create a thread.

The limits affect resources only; proof source, theorem statements, kernel
checking and axiom policies are preserved. The original logical command and
the executed command with resource flags are both retained. Setup commands
keep their original budgets and arguments.

Command starts, resource samples, streamed output, heartbeats and interruption
receipts remain available. Any timeout, memory rejection, interruption or Lean
error is unverified. The resource policy in the manifest must exactly match the
telemetry module's declared policy.

## Workflow and destinations

Place `workflow.yml` at
`.github/workflows/math-fleet-w35-q7841-fast-diagnostic.yml`. Place the other
packet files, including `sources/`, under
`research/math-fleet/workers/w35/q7841-fast-diagnostic/`.

The workflow is restricted to `tharunekam/math-work` on the w35 branch, reads
the immutable triggering commit, and grants only `contents: read`. It runs
`V51_fast` first and uploads its evidence immediately. `S01_fast` runs after the
first slice has been attempted and its artifact upload succeeds, including after
a bounded failure of that first slice. Promotion to the full-helper run still
requires actual `V51_fast` success. The exact generated runtime
configuration is restored between stages while preserving compiled caches.
Final collection metadata keeps official checking, target completion and full
q7841 completion false.

Preparation checks and local process/resource regression evidence are recorded
separately from the hosted Lean results. Parent review precedes publication and
launch.
