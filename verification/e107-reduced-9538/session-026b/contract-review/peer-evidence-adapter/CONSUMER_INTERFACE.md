# Deterministic local peer-receipt consumer

`consume_peer_packet.py` reads an already downloaded small receipt ZIP, raw
GitHub metadata, and immutable Git control objects. It makes no network request,
runs no Lean command, executes no archived program, and changes no repository
ref, proof, claim, or completion template. Its only output is a new local JSON
eligibility report. Existing output files are never overwritten.

## Required inputs

The metadata directory contains the unmodified actual REST bodies named
`run.json`, `jobs.json`, and `artifacts.json`. The latter two must include their
genuine `total_count` fields. An existing `artifacts-raw.json` may be copied
byte-for-byte to the expected filename; no counts are inferred or fabricated.

The local Git repository must contain the actual authentication head and all
four controls at that commit. The actual workflow must equal its committed
template. The consumer uses `git --no-replace-objects show` for these immutable
reads and rejects a missing or changed source object.

The consumer also requires the preserved pending adapter, original completion
template, compact authentication report, and baseline controls in their existing
relative locations. It pins their complete bytes. Do not move the consumer in
isolation or replace those inputs with generated equivalents.

## Invocation for a future genuine receipt

Supply every identity from the actual retrieved metadata:

```bash
python consume_peer_packet.py \
  --packet ACTUAL_SMALL_RECEIPT.zip \
  --metadata ACTUAL_RAW_METADATA_DIRECTORY \
  --repository /workspace/scratch/448e01ac7b0a/math-work \
  --head ACTUAL_AUTHENTICATION_COMMIT \
  --run-id ACTUAL_AUTHENTICATION_RUN \
  --job-id ACTUAL_AUTHENTICATION_JOB \
  --artifact-id ACTUAL_RECEIPT_ARTIFACT \
  --attempt ACTUAL_ATTEMPT \
  --output NEW_ELIGIBILITY_REPORT.json
```

The placeholders above are interface descriptions. No future successful run,
job, commit, artifact, or report has been filled in.

## Exit and report semantics

| Exit | Meaning |
| --- | --- |
| `0` | The reviewed small receipt and its source-bound hosted full-authentication result satisfy the two owned scopes' evidence requirements. `completion_eligible=true`; `claims_released=false`. |
| `2` | The exact preserved historical peer refusal was authenticated. `receipt_authenticated=true`; `completion_eligible=false`; no full-native-payload acceptance. |
| `1` | An input is unsupported, incomplete, inconsistent, or fails a binding. No completion eligibility. |

The report keeps `local_full_original_archive_read=false`. A later successful
result would attribute full archive and object authentication to the reviewed
hosted reader, not to this local consumer. The consumer retains the same limits
on runtime trust, reused-module replay, and upstream acceptance as the pending
adapter. Root must still verify current ownership before any ledger release.

## Source repair policy

The current success path recognizes only the exact independently reviewed
top-level-anchor advisory reader:

```text
43,971 bytes
SHA256 94d8617db548cd4a1b5be091d23810399ccf25d25916e1ebd74943a8b131cc3f
Git blob 940ca8ead7127daacd1f3d80eb91359516a2d6d9
```

This is a source approval, not evidence that the proposal has been committed or
run. A successful consumption additionally requires those exact bytes at the
actual authentication commit, an unchanged reviewed wrapper, the corresponding
reader pin as the sole request/workflow change, genuine successful terminal
metadata, actual reader output, all inventories, original source bindings,
native receipts, and literal contracts.

A textually different owner repair is rejected until it receives a fresh
independent review and a separately recorded consumer revision. The old
`891d4e0a…` reader is supported only for the exact observed refusal fixture and
can never authorize completion.

## Actual refusal fixture

The single real fixture uses run `49250930116`, job `151520506386`, artifact
`16732478738`, attempt `1`, and head
`736b639e7d7fbfc13320cf11efbc5006498504a5`. Its actual invocation, raw stdout,
empty stderr, exact executed consumer bytes, and report are preserved under
`consumer-tests/`.

The invocation completed **397 checks and exit 2**, with status
`AUTHENTICATED_PEER_REFUSAL`, `receipt_authenticated=true`, and
`completion_eligible=false`. No synthetic success packet or inferred proof
result was produced. Optional fixture expansion was stopped after this actual
refusal; further verification is limited to concrete independent-review issues
and the next genuine observed receipt.
