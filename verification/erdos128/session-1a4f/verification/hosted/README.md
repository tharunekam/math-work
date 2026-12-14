# Pinned hosted numerical pilots

Session: `sess-20261214-0603-1a4f`.

This is an inactive hosted pilot packet. It prepares the exact upstream
Lean and Mathlib environment, verifies the six generic certificate modules,
then verifies `Numeric.Common`, `Numeric.Pilot031`, `Numeric.Pilot049`, and
an independently generated type-guard module. It does not claim the full
D0 donor or the registered Erdős 128 theorem.

No `active.json` or `.github` workflow is created by this directory's
scripts. The workflow is stored as `workflow.draft.json`. The root session
owns activation through the already claimed workflow path
`.github/workflows/erdos128-d0-session-1a4f.yml`.

## Exact scope

| Pilot | Frozen tree path | Row count | Purpose |
| --- | --- | --- | --- |
| 031 | `0011001` | 29 | Small exact leaf with two half candidates |
| 049 | `0011111010001000` | 38 | Larger exact leaf with scaled path rows and large integers |

The signed path guards in `pilot.expected.lean` were reconstructed from
the complete frozen rational tree. `pilot-paths.json` records those
integer rows and betas. Static review checked that the independent
expressions match the intended pilot systems. The hosted gate compiles
and replays these literal equalities and explicit existential half types;
static matching alone is not reported as a Lean result.

The request binds the committed compressed packet
`verification/erdos128/session-1a4f/search/refined.json.gz`, SHA256
`a91ad8d4d8c8203e6f89d1d5bba10e5c120f11b7fbec0782435cf10d96e1b294`.
Both freezing and hosted execution independently decompress it and check
the 7,365,135-byte raw packet's SHA256
`ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58`.
The raw JSON need not be committed.

## Environment and gate sequence

`prepare.py`, `pins.json`, and `common.py` are byte-preserving copies of
the existing D0 hosted environment harness. Bootstrap remains restricted
to GitHub Actions. The release archive is authenticated by SHA256;
Lean 4.33.1 must report compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Formal Conjectures and
all nine dependency revisions must match the pinned manifest, including
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

`run_pilot.py` adapts the prepared runtime's `vars` layout to the local
generic/numeric checkers' runtime layout. It runs the existing, frozen
checkers sequentially:

1. The six generic source modules and their exact type guard must pass
   strict compilation, separate fresh kernel replay, and named axiom
   auditing.
2. The numeric driver authenticates and copies the verified generic
   objects and all available companions into its own build namespace.
   This preserves the import-path fix for the `E128Session1a4f` namespace.
3. `Numeric.Common`, the two pilot modules, and the independent type-guard
   module each pass `-j1 -DElab.async=false -DwarningAsError=true` followed
   by a fresh `leanchecker` process.
4. Twelve named declarations are audited: `checked`, `tree_checked`, and
   `conditional` for each pilot, plus system equality, checked-leaf type,
   and explicit half-existence type for each independent guard. Only
   `propext`, `Classical.choice`, and `Quot.sound` are permitted.

The numeric driver receives `--jobs 1` and a per-command timeout of 1,800
seconds. The workflow allows 120 minutes for the entire job. A timeout,
signal termination, compiler warning, missing source, unexpected axiom,
missing module, or failed kernel is a failed job. There is no proof-stage
failure allowance. All source bindings are checked again after execution.

## Freeze and activate

First commit the reviewed harness, generic modules, both pilot modules,
their manifests, independent guard, and compressed packet. Freezing uses
an already existing immutable source commit and verifies every requested
file against its actual Git blob bytes and current reviewed bytes:

```sh
python3 -I verification/erdos128/session-1a4f/verification/hosted/freeze.py \
  --repository . --source-commit SOURCE_COMMIT
```

This writes `requests/pilots-031-049.json` and `active.draft.json`.
It refuses a conflicting existing request and does not activate anything.
The root session can then install the reviewed draft as the claimed
workflow and the reviewed selector as `active.json` in a separate
activation commit.

The workflow checks out its control files, verifies the active request's
SHA256, and checks out the exact frozen source commit into a separate
`source` directory. The request pins every proof and checker file used by
the pilot. The runner also binds its own control code and environment
pin file, so later control edits require a new frozen request.

## Evidence

The outer `pilot-proof/verdict.json` passes only after both subordinate
verdicts pass and every requested numeric module and named audit is
accounted for. It retains null verdicts for the full donor and registered
problem. The environment receipt, both subordinate receipts, every original
stdout/stderr stream, command, exit code, source/object hash, literal guard,
and final hash index are uploaded on success or failure under a run- and
attempt-specific artifact name.

`static-review.json` records the completed local Python syntax, inactive
workflow, environment-source identity, packet hashes, and independent
path-expression review. No hosted or local Lean success is inferred from
that static review.

## Subsequent full run

The complete source manifest is
`verification/erdos128/session-1a4f/emit/full/numeric-manifest.json`:
35 modules comprising `Numeric.Common`, 33 disjoint subtree modules
covering all 1,529 leaves, and `Numeric.Full`. The intended next hosted
stage assigns the 33 subtree modules across a bounded matrix, preserves
all required source and kernel gates, and performs the full assembly in a
separate job that requires every subtree receipt. The old 16-job D1
workflow provides the artifact-authentication precedent. This pilot
workflow neither starts that matrix nor treats its two leaves as coverage
of the complete tree. The final donor bridge and literal original D0
contract remain separate required gates after numeric assembly.
