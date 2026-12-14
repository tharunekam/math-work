# Independent authentication of the actual Group0 hosted run

Owner/reviewer: `sess-20261214-0410-df99`, within the existing
`e107_group0_reducer_df99` and `e107_group0_closure_df99` scopes.

**Prepared; the actual completed run artifact is pending. No proof acceptance
is claimed by this preparation.**

## Live run binding

- Repository: `tharunekam/math-work`
- Activation commit: `98b1876804f7b45cf6fa50340a866d4ae684c423`
- Run: `49215516278`, attempt `1`
- Workflow: `453009188`
- Job: `151404930457`
- Expected artifact name: `e107-packet-group0-df99-49215516278-1`

`live-run-binding.json` preserves these observations. The verifier itself remains
generic and requires every actual run identifier explicitly, including the
artifact ID once GitHub supplies it. All comparisons fail closed.

## Required external inputs

The caller must save fresh direct GitHub API responses, separately from the ZIP:

- `metadata/run-final.json`: the actual completed workflow run object.
- `metadata/jobs-final.json`: the complete jobs response for that exact attempt.
- `metadata/artifact.json`: the actual artifact object, including its digest and
  workflow-run origin.
- The original downloaded artifact ZIP, without modification or repacking.

These inputs must be collected directly from live GitHub, not constructed from
claims inside the artifact. The verifier does not send network requests, mutate
Git, activate workflows, run Lean, or use another session's result.

The local math-work Git repository must contain the actual activation commit.
The verifier reads its exact committed gate and candidate files. The independent
reviewed control files, original formal-conjectures lakefile, and actual earlier
six-stage linter receipt are frozen under `frozen-gate/`, with SHA256 pins inside
the verifier. The formal runtime and all tool/source pins remain exact.

## Invocation after the actual artifact is available

From the workspace root:

```sh
python3 audit/group0-artifact-df99/authenticate.py ORIGINAL_ARTIFACT.zip \
  --metadata ACTUAL_METADATA_DIRECTORY \
  --repository e107 \
  --activation-commit 98b1876804f7b45cf6fa50340a866d4ae684c423 \
  --run-id 49215516278 --attempt 1 \
  --workflow-id 453009188 --job-id 151404930457 \
  --artifact-id ACTUAL_ARTIFACT_ID \
  --report audit/group0-artifact-df99/actual/independent-audit.json \
  --text-output audit/group0-artifact-df99/actual/authenticated-text
```

## Checks required for acceptance

The external run, attempt, job, repository, branch, workflow path, activation
commit, artifact ID/name/origin, archive size, and archive SHA256 must match.
The actual activation commit must contain every exact frozen control and all
ten pinned candidate/validation sources.

Every ZIP member is checked for path traversal, normalized aliases, duplicate
names, symlinks, special files, encryption, and excessive resource size. Every
file is streamed through CRC verification and SHA256/Git-blob hashing. Every
file outside the result directory must match the exact separately uploaded gate
tree from the activation commit. Every `SHA256SUMS` entry must match, and its
inventory must cover exactly every result file. Full archive and result member
inventories are retained as compressed JSON.

Complete acceptance then requires:

- All 103 trusted upstream files, six canonical ancestors, ten original or
  validation sources, official runtime executable identities, dependency lock,
  package revisions, original project configuration, and before/after invariants.
- Six actual stock verdicts with exact source/theorem/import/target/module and
  hypothesis bodies, an authenticated guard and nonce, and standard-only final
  theorem axioms. Their contracts must match the independent executed linter
  evidence as well as the frozen gate request.
- Exactly 34 actual command receipts and 102 raw output/error/resource streams.
  Argument vectors, execution directories, timeout wrappers, exit codes,
  timestamps, stream hashes, measured command, wall time, and peak RSS must agree.
- Exactly 14 fresh native compiler/kernel pairs, the complete genuine canonical
  object seed inventory, every native source and imported object identity, exact
  independent kernel output, 16 generated type examples, and 28 ordered
  source-positioned public axiom reports. Only `propext`, `Classical.choice`, and
  `Quot.sound` are permitted.
- False flags for full Root completion, all 990 cases, and publication. Only the
  exact Group0 conclusion for cases 0 through 162 can be authenticated here.

The archive is hashed again before accepting the result. Native objects are
streamed for hashing rather than extracted, to keep local disk use small.

## Failure handling and evidence limits

Exit code `0` is reserved for complete independent authentication. Exit code `2`
means an authentic archive contains incomplete verification or lacks a complete
driver receipt; it does not claim theorem acceptance. Exit code `1` indicates
failed authentication or a missing required field. The JSON report preserves
the failure, the available actual failed command/job-step information, and the
precise boundary reached. Raw authenticated diagnostic text and checksum
inventories are retained where available.

The frozen stock checker retains at most the last 6000 characters of its inner
Lean log. All actual outer command streams and separate native diagnostics are
retained. The authenticator does not manufacture missing logs or rerun Lean.

## Preparation provenance

The earlier Group366 reader was consulted for its artifact format and reusable
authentication logic. Its source is preserved as
`reference-group366-reader.py`, with exact provenance in
`reader-provenance.json`. No previous run ID, proof result, or acceptance receipt
is used as evidence for Group0. All prior run identifiers were removed from the
new verifier; source pins and contracts are those independently reviewed for
this Group0 run.

`preparation.json` records Python syntax validation and 13 negative path/JSON
cases rejected by the helper functions. Those are software checks only and do
not represent a run-artifact authentication.
