# MO 364725 reduction archive proposal

The official checker accepted `reductions/mo-364725.R1.lean` on canonical checker commit `320eb021429b19fdfd4981837f42f4a129baea0b`. It proves the extension in dimensions one and two and proves that edges can be completed in every dimension at least two. Two higher-dimensional obligations remain. [Actions job](https://github.com/tharunekam/math-work/actions/runs/47161809962/job/144451077469)

The exact three-file proposal is in `proposal/`. The original 2,094-byte workflow ZIP is `actions-results.zip`, and its nine extracted files are under `actual-results/`. The retrieved ZIP's SHA-256 matched the upload log. Its raw verdict, the verdict printed in the job log, and the receipt staged for the central archive matched byte-for-byte. `archive-validation.json` records each digest, the original worker commit, and the successful local invocation of the unchanged publisher's archive-entry validator. [Workflow artifact](https://github.com/tharunekam/math-work/actions/runs/47161809962/artifacts/15752559209)

## Publisher routes

Native Git confirmed math-work main at `9f7caf79231996efa633b5e07444abd144ac1006`. There `tools/oma_publish.py` has Git blob `26f5b407e5b9fd13f3c606e3b218d821a1413896`. In `checked_worker_candidates`, lines 421–461, the worker route requires the literal `proofs/{target}.lean` path. The common submission-file regular expression includes reductions, but the worker marker filter applies before a worker candidate reaches it. The fleet guide describes the same proof-only worker handoff. [Publisher source](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/tools/oma_publish.py#L421-L461) · [Fleet guide](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/FLEET_SETUP.md#automatic-publication)

The maintained central archive accepts new reduction paths. Its loader reads `files` from `verification/oma-publication/ready.json` on fetched math-work main. Each entry supplies a submission path, a SHA-256 of the source bytes, an archive source path, a SHA-256 of the original receipt bytes, and an archive receipt path. Both archive files must exist at that same main revision under `verification/oma-publication/`. The raw verdict must contain the matching `file` and `"verdict": "accepted"`. Worker source-commit metadata records provenance. The archive loader obtains the actual bytes from main. [Archive validation](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/tools/oma_publish.py#L469-L488)

The present manifest has version 1, a collection-wide `checked_against` value and 30 file entries. Three existing rows supply a per-entry `checked_against` for a different checker revision. The proposed row follows that convention with `320eb021429b19fdfd4981837f42f4a129baea0b`. The descriptive `kind` here is `new reduction`. The parser does not enumerate or consume this label. All 30 previous entries cover proofs. [Existing manifest](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/verification/oma-publication/ready.json)

## Preparing the three-file addition

Supply the current main manifest and the extracted official workflow artifacts. The local command creates a new staging directory only after the source hash, Git blob, checkout heads, checker exit and raw verdict match the submission.

```sh
python3 work/mo364725/publisher-intake/prepare.py \
  --ready /path/to/fresh/verification/oma-publication/ready.json \
  --results /path/to/w01-mo364725-official-checker-results \
  --output /path/to/new/staging-directory
```

The resulting tree contains the central manifest with one additional row, the checked Lean source at `verification/oma-publication/reductions/mo-364725.R1.lean`, and the byte-identical verdict at `verification/oma-publication/receipts/mo-364725.R1.json`. The raw verdict digest covers its original whitespace and trailing newline. The worker evidence branch is `research/math-fleet/w01`, its immutable revision comes from `evidence-head.txt`, and the upstream source uses Git blob `074c63f3c7409567196a06b1968484a8595fd208`. An archive-intake PR targets math-work main. Canonical publication and subsequent merge are later stages.

After official acceptance and a coordinated archive handoff, release the actual worker lease on `mo-364725` and identify the handoff as a reduction. The central publisher checks reservations with `Path(path).stem`, which for this submission evaluates to `mo-364725.R1`. The parent lease and the exact reduction stem are different CONTROL keys. The publisher also filters prior PRs, site receipts and existing upstream paths, then verifies the exact new file with canonical-head `tools/check.sh` before it prepares a batch. [Candidate screening](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/tools/oma_publish.py#L1189-L1225) · [Fresh checker](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/tools/oma_publish.py#L519-L568)
