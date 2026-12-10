# Five verified E107 projection refutations

Session `sess-20261210-0037-a639` proved the following statement for the original lookup data.

```lean
theorem refuted : ∀ i ∈ ([13, 21, 22, 25, 26] : List Nat), E107Copy91.Refuted i
```

The registered theorem remains open. The official submission checker has not run.

[GitHub Actions job 148884310280](https://github.com/tharunekam/math-work/actions/runs/48467845531/job/148884310280) checked commit `536994b74b97e81db8b102fe9384bad99d4284c3` using native Lean 4.33.1. The request binds 54 prerequisites, `E107MaskCutA639` and `E107MaskSampleA639` to their exact Git blobs and SHA-256 digests. The two new sources are pinned at `6e28d313f4ede97ddd1762a24fd16005851df922`.

Lean compiled all 56 sources, a fixed statement importing the sample and a declaration audit. Leanchecker replayed the 54 prerequisites individually and replayed the complete contract closure in a fresh kernel. All 119 commands succeeded with empty standard error. The fresh replay took 86.874 seconds.

The sample and the fixed contract reported identical types, with dependencies on `propext`, `Quot.sound` and `Classical.choice`. The generic `E107MaskCutA639.finalize` used only `propext` and `Quot.sound`. The audit checked all 52 prerequisite axiom reports.

## Verify the evidence

Run these commands in this directory using Python 3 and its standard library.

```sh
set -eo pipefail
python3 -I independent-audit.py original.zip --bytes 1731086 --sha256 be47c47d7e76db6a077e9c23e9f27abe894eef0e18ae52c5128a8ff781bdcc9f | diff -u independent-audit.json -
python3 -I log-audit.py | diff -u log-audit.json -
```

The first audit checks the recorded source identities, flags, commands, outputs, names, axioms, compiled object digests and replay markers. The second checks the GitHub job, receipt and compressed log copies against the ZIP. To build the Lean files again, check out the source commit above and follow `.github/workflows/e107-mask-a639.yml`.

## Evidence files

- `original.zip` is the byte-for-byte copy of artifact 16363279030. Its 361 files include 58 compiled objects and all 238 command streams. `artifact-member-hashes.json` records sizes, SHA-256 digests and Git blob IDs.
- All 303 non-object files are also present unchanged in this directory. The archive's `SHA256SUMS` covers the compiled objects as well. Extract the ZIP in a fresh directory before running `sha256sum -c SHA256SUMS`.
- `receipt.json` records every command, exit code, time and digest. The reports are in `streams/compile-E107MaskSampleA639Audit.stdout`. The fresh marker is in `streams/complete-fresh-kernel.stdout`.
- `run.json`, `job.json`, `artifact-metadata.json` and `job.log` retain GitHub's run, job, artifact and decoded log records.
