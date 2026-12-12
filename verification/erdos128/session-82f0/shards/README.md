# Exact sibling proof import preflight

This is a separate, bounded adapter for baseline leaves 28 and 29 of the exact
full-threshold D1 packet. They are genuine siblings: the last mask is 3568, with
opposite signed halfspace rows. Their parent retains the eleven common ancestor
rows. The preflight must compile that parent from the two opaque child theorems
and the reviewed `FullExplicit.split_sound` helper.

The current schema accepts only two shard IDs, `left` and `right`, and exact cell
IDs `baseline:28` and `baseline:29`. It cannot activate the full 1,694-leaf proof.
No live workflow or selector is created by these scripts. The registered stock
checker and the existing `harness/run.py`, `prepare.py`, `common.py`, and pins are
unchanged. Modular research acceptance is separate from the 524,288-byte stock
submission format and from the registered 16-vertex target.

## Frozen plan

`active.json` will bind an immutable `plans/*.json` by byte count, SHA256, and Git
blob hash. The plan has schema version 1, kind `E128_TWO_SHARD_PREFLIGHT`, the exact
shared mathematical `source_commit`, the unchanged `pins` binding, and both
`whole_domain_binding: false` and `registered_stock_verdict: null`.

`shards` is ordered `[left, right]`. Each entry contains `id`, its singleton
`cell_ids`, a request binding including its repository `path`, and `exports` in
the exact order of that request's source modules. Each shard request is an
ordinary frozen `E128_DONOR_SUPPORT` request for the unchanged support runner.
The independent guard is `E128Expected82f0`, and every mathematical source module
is exported; neither the guard nor the separate axiom-audit module is exported.

`assembly` contains its independent request binding and `imported_modules`, the
sorted exact union of the two export lists. Its new source modules include the
actual sibling parent. They may not shadow any imported module. Its literal
guard independently spells the child and parent rows and graph conclusion, and
its named-axiom targets include the parent, children, split helper, and guards.

All three requests use the same immutable source commit and pinned package
closure. No per-command compile or kernel timeout can exceed 1800 seconds.

## Evidence and object boundary

Each shard executes the original runner with `--output e128-shard-proof` under
the actual GitHub workspace. `bundles.py` then authenticates the immutable source
streams, request/contract bytes, compiler and package closure, all actual strict
compiler and fresh kernel commands, exact working directories and timeouts,
fresh named axioms, and every produced object hash. It also checks the raw
environment result, lake manifest, compiler/formal/package command outputs, and
the genuine Lake search path. The original optional cache retry is recognized
only when its retry succeeded; its initial exit remains recorded.

Two artifacts are uploaded per shard. The receipt contains original byte logs,
staged sources, runtime/control data, and object bindings. Its receipt index
covers only the files actually present; the original full produced-file index
is retained under an explicitly historical filename. The object artifact holds
only the exact allowlisted `.olean` files plus a manifest bound to that receipt.

The dependent job first queries the actual run's artifact metadata with read
access, binds exact run/attempt/control commit and artifact IDs, and rejects
missing, duplicate, expired, or oversized artifacts. It downloads the original
ZIPs and requires exact GitHub size and SHA256 matches before extraction. API
authorization is never forwarded to signed storage redirects. Extraction
rejects duplicate paths, traversal, symlinks, special entries, encryption, and
unbounded expansion.

Before copying any import, the final adapter authenticates both full receipts
again and checks the exact object union. Every shared dependency must have
identical bytes across both shards; a mismatch fails the job. It compiles only
the new parent and independent final guard using the same strict flags, runs
fresh kernel checks, imports them again for fresh named axioms, and rechecks
that every imported object is unchanged. A pass states only the actual
conditional sibling-parent theorem and generic helper scope.

Every failure path uploads small original raw environment/proof logs even when
no accepted bundle can be produced. A failed shard does not cancel the other
shard. Final assembly fails when either shard is incomplete. Partial objects are
never promoted to accepted import bundles.

## Local validation and activation

`test_bindings.py` tests transport rejection using explicitly non-Lean byte
fixtures. An optional `E128_ACCEPTED_ENVIRONMENT_FIXTURE` points to an existing
authenticated raw environment and enables mutation tests against copies of that
real evidence. The first recorded suite has 18 passing cases. This does not
compile Lean or replace the positive hosted import test.

`build_workflow.py` writes only `workflow.draft.json`. Activation requires a
separate exact source/request/plan checkpoint, independent adapter and literal
contract review, and publication of the already-claimed workflow path. The
existing support workflow remains unchanged. Full-source archive ingestion and
a larger shard schedule are later, separately reviewed extensions.
