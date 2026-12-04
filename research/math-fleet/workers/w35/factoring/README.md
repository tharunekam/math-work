# W35 hosted ECM matrix draft

This packet is ready for root review and publication to `tharunekam/math-work`
on `research/math-fleet/w35`. It performs read-only factor discovery only;
it has no proof acceptance, claim update, publication or repository-write code.

## File mapping

| Local draft | Destination in math-work |
| --- | --- |
| `hosted-draft/factor_ecm.yml` | `.github/workflows/math-fleet-w35-factor.yml` |
| `hosted-draft/factor_manifest.json` | `research/math-fleet/workers/w35/factoring/manifest.json` |
| `hosted-draft/factor_run.py` | `research/math-fleet/workers/w35/factoring/run.py` |
| `hosted-draft/factor_inputs/*.txt` | `research/math-fleet/workers/w35/factoring/inputs/*.txt` |

The manifest contains ten exact cofactors: L and M for q=7321,7561,7817,7841,
9497. Each input hash, removed known factors and original Aurifeuillean
identity are verified independently before a job starts.

## Run scope

* Push trigger only on the three exact workflow/manifest/script destination
  paths above, on the w35 branch. An input change must be accompanied by a
  manifest hash update. Other worker checkpoints do not launch the matrix.
* Repository/ref guards and `contents: read`; checkout does not persist
  credentials. No dispatch or pull-request trigger.
* Ten jobs; max-parallel=6; fail-fast=false; per-job timeout=60 minutes.
* Each job runs 16 curves on its unchanged pinned input at B1=500000,
  requested B2=50000000, sigma=1000000 through1000015. This seed block does
  not overlap local search-a or search-c curves. Future batches must use a
  new seed block and batch ID.
* Each curve has a180-second cap and128MB stage-2 cap. The script has a
  50-minute total budget to leave time for receipts and uploads.

GMP-ECM7.0.4 is built independently from the author's official release archive,
SHA-256 `0cf7b3eee8462cc6f98b418b47630e1eb6b3f4f8c3fc1fb005b08e2a1811ba43`.
The build disables shared libraries and optional ECM assembly. System GMP's
actual version and the resulting executable SHA-256 are recorded. A positive
control must recover a nontrivial multiple of the known factor470461 from
the original q7841 L component before searching.

## Results and auditability

Artifacts retain the exact input, manifest and runner source; source archive
hash; build commands and logs; executable hash and configuration; every curve
command, timing, exit/timeout result and raw stdout/stderr; and independent
Python integer divisibility and modular-exponentiation checks on every factor
reported. The factor checks do not claim primality or Lean verification.

The same original input is used for all16curves so every run is reproducible
directly from the manifest. Repeated factors may occur and are not counted as
distinct discoveries. Completed curves are checkpointed immediately. A failed
or interrupted run is marked incomplete/error rather than being recorded as a
completed negative search.

Checksum and artifact-upload steps use `if: always()`. Each artifact is named
with the exact input ID, triggering commit and run attempt, and retained30days.
The runner's internal deadline leaves upload headroom; a hard runner loss or
GitHub outage can still prevent upload and is not a mathematical result.

## Validation performed

```sh
python3 hosted-draft/factor_run.py \
  --manifest hosted-draft/factor_manifest.json \
  --inputs-root hosted-draft/factor_inputs --validate-all
```

This validated all10hashes, exact cofactor identities, and divisibility in
`2^(2*q)+1`. The official ECM archive has already been built locally and its
positive-control factor was independently checked. This draft has not yet
been pushed, triggered or run in GitHub Actions.
