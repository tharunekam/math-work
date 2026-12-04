# Canonical-cache q7841 diagnostics

This packet prepares the exact Git objects needed by the canonical ancestor
stager, then checks three frozen diagnostic sources in one runtime:

1. `V51_fast`: the original fast node51 candidate, with ten declarations.
2. `V51_batched`: the reviewed Node51BatchedV2 candidate, with eleven declarations.
3. `S01_fast`: the lower leaves and fast node1, with thirteen declarations.

Each stage has fixed full-type guards, complete positioned axiom audits, and an
immediate artifact upload. Later stages run after an earlier bounded failure,
provided that the earlier attempt's receipts were uploaded. Actual acceptance
of `V51_batched` and `S01_fast` is required before a full batched-helper run;
success of the unbatched comparison is not required. Every full-proof, official
checker and catalogue-completion flag remains false in this diagnostic packet.

## Observed staging failure and exact cache preparation

Run 47427479990 failed before either Lean proof was checked. The original
60-second `oma_stage.lean` command was waiting on nested Git HTTP processes.
Its timeout interrupted the Git operation and left an index lock. That was an
infrastructure failure, not a proof verdict.

The earlier successful S00 artifact already contains the five exact canonical
source blobs used by the unchanged Lean import parser. The pinned archive and
manifest in this packet contain those same bytes and their provenance.

`warmup.py` checks the archive and manifest hashes, every path/size/SHA256/Git
blob-header SHA1, the checker HEAD, and the corresponding entries of the pinned
Git tree. It then writes only those exact Git objects using `git hash-object -w
--stdin`, and reads each resident object back to compare its actual bytes. It
does not materialize a worktree source or change an index, ref, configuration,
checker program, compiler, proof statement or proof body.

All warmup Git subprocesses have an empty transport allowlist. A preexisting
index lock, including a dangling symlink, is rejected without deletion. Full
worktree and non-object Git metadata snapshots must match before and after.
The original checker restoration and staging commands then run with their
original policies and deadlines, with their exact prerequisite blobs resident.

## Resource controls and integrity

The corrected telemetry is byte-identical to the independently tested previous
fast diagnostic telemetry. It registers each child session and scans global
process parent/group/session/start-time identities. Candidate compilation keeps
the 300-second limit, `-M2048 -j1`, at most 3 GiB aggregate RSS, and the host
memory reserve. Virtual address/data limits remain omitted for the documented
Lean allocator compatibility reason. All limits affect resources only.

The shared helper engine, canonical checker and exact toolchain pins are
unchanged. Warmup has a separate receipt and upload before runtime setup. Each
Lean invocation still verifies source identities, canonical inputs, exact
signatures and every declared theorem's transitive axioms.

## Deployment layout

Place `workflow.yml` at
`.github/workflows/math-fleet-w35-q7841-prefetched-diagnostic.yml`. Place the
remaining packet files under
`research/math-fleet/workers/w35/q7841-prefetched-diagnostic/`, preserving
`sources/`. The workflow is restricted to the w35 branch in
`tharunekam/math-work`, checks out the immutable triggering commit and grants
only `contents: read`.

The preparation review records positive cache hydration with unchanged
checkout metadata, rejection of a modified archive and dangling index lock,
the independent transport-policy control, and all three source/type/audit
checks. Those preparation controls do not constitute hosted Lean acceptance.
