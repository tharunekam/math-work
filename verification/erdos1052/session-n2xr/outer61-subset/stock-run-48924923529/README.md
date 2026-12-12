# Outer61 actual-fork stock acceptance

Session: `sess-20261211-2304-n2xr`.

The unchanged official checker accepted the exact publication fork commit in run
[48924923529](https://github.com/tharunekam/math-work/actions/runs/48924923529), job
`150472963785`, attempt 1. The stock command exited 0 after
1256.694420818 seconds, without a canonical-prebuild retry. The original
diagnostics contain zero errors, seven nonfatal warnings, and three information
messages. Source warnings were preserved.

## Exact bindings

| Item | Value |
|---|---|
| Worker | `cef3d622e457234987c04b8fdce783efdab7878f` |
| Verification mode | `submission_replay` |
| Actual fork repository | `tharunekam/open-math-agents` |
| Actual tested commit | `5dd8a0aba524b192d578bdd835a4765744977a53` |
| Actual tested tree | `05ca1320b99e68e147e58d29acb07ae4dd801ed0` |
| Sole canonical parent | `3a940323db2da627117089ffd0895be86517d379` |
| Source bytes | 457496 |
| Source SHA256 | `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978` |
| Source Git blob | `89999144a3303ebbb0bb440a00663fa657407a03` |
| Original artifact ID | `16595169897` |
| Original ZIP bytes | 152826 |
| Original ZIP SHA256 | `9f96f510a027d24b2df06a54a47d60ef41f8b7cb9c09d5195da6e6d398020fae` |
| Raw receipt SHA256 | `ca9ebefa13155ccf584ff4295c07b56dc0bf7e80a948a99fba5823857e6093f5` |
| Raw verdict SHA256 | `f91f6afd2ebb74e9518baf56f3e789dcdefc5da333434d5c1819d2e280c99ae7` |
| Full job log SHA256 | `0f78eeecb4be686b5a22621e98f83004b38fb4b0cfa4f9b974f897071892e222` |

The single added proof is
`proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean`.
The theorem is exactly `OMA.solution` at the registered parent reduction's
`H2` proposition. The required import is unchanged at blob
`a85f570615805b4f734d39b1c2969d3d8f81d114`.

Lean is 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`;
the formal repository is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`.
All six trusted checker/catalog inputs match the immutable canonical base and
their before/after snapshots. The actual fork's commit, tree, sole parent, exact
one-file diff and proof bytes match both before/after submission bindings.

## Evidence layout

- `artifact.zip` is the untouched original ZIP, verified against GitHub's
  digest and size. It preserves all 25 regular members.
- `archive/` contains every original member extracted byte for byte. Its
  original `SHA256SUMS.json` indexes the other 24 members; no member is omitted.
- `zip-member-index.json` independently indexes all 25 ZIP members.
- `archive/receipt.json`, `archive/verdict.json`, `archive/commands.json`
  and all stdout/stderr streams are the original checker evidence.
- `job.log` preserves the complete decoded GitHub job log; its embedded receipt
  equals the original archived receipt. The connector readback is retained.
- Completed run/job/artifact metadata and the immutable run binding are kept
  beside the ZIP. `poll-history.json` records the observed monitoring history;
  its first cached activation record explicitly has no retained fetch timestamp.
- `audit/` contains frozen authentication scripts, their complete adaptation
  patches, exact canonical inputs, immutable worker/fork readbacks and the
  independent support review. `stock-parsed.json` and
  `independent-review.json` record this agent's completed authentication.
- The independent terminal review is retained in `terminal-independent-review/`.
  Any subsequent root review is retained as a separately indexed follow-up.

The source has four imports. Reconstruction from the exact source and canonical
guard gives generated guard, nonce and axiom lines 4629, 4630 and 4631. The actual
nonce is `OMA_AUDIT_e24a8ebd46d763c5dea722cec401ed3e`. The reported axioms are
`propext`, `Classical.choice`, and `Quot.sound`, all in the stock allowlist.
The initial accepted source from run `48920464075` is byte-identical.

The seven warnings are the existing module-docstring warning at source line 6
and six unused `Finset.mem_insert` simp arguments at lines 4217, 4316, 4376,
4396, 4446 and 4466. Neither source nor checker settings were changed to hide them.

## Local authentication

From this directory, the frozen verification commands all exited 0:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 audit/authenticate_actual_artifact.py artifact.zip artifact-metadata.json archive --binding run-binding.json
PYTHONDONTWRITEBYTECODE=1 python3 audit/parse_stock_diagnostics.py archive --expected-source-sha256 e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978
PYTHONDONTWRITEBYTECODE=1 python3 audit/review_actual.py . --binding run-binding.json --initial-archive ../stock-run-48920464075/archive
```

The official Lean command and exact working directory are in the original
receipt and command list. The complete archive inventory provides byte counts,
SHA256 values and Git blob IDs for every preserved file; it excludes itself to
avoid a circular hash.

This checkpoint records actual-fork acceptance. It does not assert an upstream
PR, merge, signed intake receipt, or leaderboard credit. Shared ownership and
publication are coordinated by the root session.
