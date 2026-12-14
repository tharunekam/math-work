# D2 literal-core verification harness — session 46fb

This is an **inactive** hosted verifier for the two claimed D2 scopes. It creates no
workflow or activation file. The source owner commits, reviews, and activates an
exact frozen request. A support result does not prove the D2 donor, registered H2,
or Erdős 128 and is not a stock upstream verdict.

## First concrete request

`specs/reflection-and-rows.json` covers the two candidate modules
`E128Session46fb.Reflection` and `E128Session46fb.TwoRows`. It names all 14 source
theorems and four independently stated contracts in
`contracts/reflection-and-rows.lean`. The orientation-limited donor and the full
donor remain explicit premises in their respective contracts.

Commit both source files, this specification, and its independent contract first.
Then freeze the exact committed tree from the repository root:

```sh
python3 -I verification/erdos128/session-46fb/harness/freeze.py \
  --repository . --source-commit <full-source-commit> \
  --spec verification/erdos128/session-46fb/harness/specs/reflection-and-rows.json \
  --output verification/erdos128/session-46fb/harness/requests/reflection-and-rows.json
```

The freezer refuses overwrite and reads all Lean files and the specification with
`git show` at the immutable commit. It prepends the original four-module dependency
chain, whose bytes are bound to W9061604's original commit
`cab699ae1168696a0bef6ff3be234429737df6b2`. Existing session-82f0 copies are reused
only if all byte lengths, SHA-256 hashes, and Git blob IDs match `originals.json`.

## Source interface for later certificates

A specification contains `schema_version: 1`, `mode`, a topologically ordered
`modules` list of `{module,path}`, and explicit `theorems` for named axiom coverage.
Module `E128Session46fb.Foo` must be at `lemmas/E128Session46fb/Foo.lean`.
Optional `data` lists exact certificate/manifest paths in this session's directory.

- `mode: support_lemma` requires a committed independent `contract_path` and a
  `contract_theorems` list under `E128Expected46fb`. The contract must spell out the
  genuine mathematical milestone and retain every remaining premise. No donor
  completion flag can be set in this mode.
- `mode: full_d2_endpoint` requires `donor_theorem`. The fixed contract generator
  expands the exact original 2/5 donor and checks its registered `SparseOn true
  (ImageRegion 2)` type. Optional `transfer_theorem` adds the original rows 1 and 4
  without a donor premise. `transfer_selector` is either `explicit_rows` (default,
  theorem takes `k = 1 ∨ k = 4`) or `row_domain` (theorem takes `rowDomain k = 2`).
  `contract_imports` can name final modules; otherwise the last source module is
  imported. A smaller independence threshold requires a separate support contract,
  never this full endpoint mode.

The first support request uses 1,200 seconds per compiler process, 900 seconds per
fresh kernel process, and a 5,400-second overall verification budget. Every process
is also capped by the remaining overall budget. Larger generated certificates
must use separately reviewed requests or shards; this harness launches no search.

## Gates and receipts

The base driver, byte-preserving recorder, pinned environment setup, and original
source copies follow the successful session-82f0 donor harness. `provenance.json`
records the exact donor files used. This adaptation adds explicit source-tree and
committed-spec binding, original-source checks, before/after clean runtime checks,
bounded total time, and position-bound Lean JSON axiom reports.

1. `prepare.py --bootstrap` runs only on GitHub Actions. It verifies the official
   Linux archive SHA-256, installs exactly Lean 4.33.1, and checks compiler commit
   `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f9…`, and all
   nine locked dependency commits, including Mathlib `0df444a3…`. It rejects dirty
   tracked sources and changed manifests. A version-only local preparation cannot
   masquerade as an authenticated release receipt.
2. `run.py` checks every frozen source hash, Git blob, and byte length; compiles all
   original/generated modules and the independent contract with `-j1
   -DElab.async=false -DwarningAsError=true`; then runs a separate
   `leanchecker --verbose <module>` on each actual object.
3. A fresh strict Lean process imports the checked objects and prints each named
   axiom dependency. Only one genuine JSON information message at the exact audit
   file and line is accepted per theorem. Allowed axioms are exactly `propext`,
   `Classical.choice`, and `Quot.sound`. Wrong names, lines, duplicates, missing
   reports, warnings, malformed output, or additional axioms fail the check.
4. All inputs, objects, binaries, formal/dependency identities, and tracked-source
   cleanliness are checked again. The receipt includes actual commands, UTC times,
   exit codes, timeout states, raw stdout/stderr bytes, all source snapshots,
   resulting objects, independent contract, runtime records, and SHA256SUMS.

No acceptance is inferred from source generation, rational certificate replay,
Python selfchecks, or an earlier run. `registered_stock_verdict` is always null.

## Owner-controlled activation

After independent review of the frozen request and contract, the owner may copy
`workflow.draft.json` verbatim to the narrowly claimed path
`.github/workflows/erdos128-d2-session-46fb.yml` (JSON is valid YAML), and create
`active.json` with these fields:

```json
{
  "request": "verification/erdos128/session-46fb/harness/requests/reflection-and-rows.json",
  "request_sha256": "<actual-request-sha256>",
  "source_commit": "<full-source-commit>",
  "mode": "support_lemma",
  "attempt": "reflection-and-rows-01"
}
```

The workflow responds only to its dedicated path or `active.json`. Archiving
evidence or committing new proof sources does not start another run. It uses
read-only contents permission, commit-pinned Actions, no persisted credentials,
a sparse immutable checkout, and an always-run raw artifact upload. It performs
no Git push, upstream write, signing, or publication. Inspect the actual run and
artifact before recording any scope as proved.
