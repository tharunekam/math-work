# Original D2 final receipt reader

This reader is data-only. It authenticates source-bound evidence from the original run49250059132/attempt1. It does not run Lean, load object bodies, execute extracted Python, or change Git state.

## Invocation

```text
python3 -I authenticate_final_receipt.py \
  --control-root WORK/control \
  --plan WORK/control/verification/erdos128/session-46fb/shards/full-d2/plans/full-d2.json \
  --archive WORK/original-final-receipt.zip \
  --receipt WORK/final-receipt \
  --metadata WORK/actual-final-metadata.json \
  --shard-reports WORK/shard-reports \
  --output WORK/final-authentication.json \
  --require-pass
```

`--receipt` must be a safely extracted copy of the original final ZIP. The reader independently hashes the full ZIP, streams every file through its CRC check, rejects unsafe/duplicate/special paths, and compares every extracted byte and directory with the ZIP inventory. Original final ZIP bytes must remain available until the reader finishes.

`--metadata` has exactly four keys: `run` (actual raw REST run object), `jobs` (actual REST response with `total_count` and `jobs`), `artifacts` (actual REST response with `total_count` and `artifacts`), and `artifact` (the selected final receipt artifact object). It binds original run49250059132, attempt1, workflow453243960, activation557df7a130380f9fa441082580f8239fcf2c6bf9, all26successful jobs, and all50actual artifact identities.

`--control-root` contains the exact original21 harness/adapter files in their original repository paths, plus both `plan.source_materialization.request` and `.commit_payload`. The adapter directory must contain exactly its original11 Python files; no local copied authenticator or cache belongs there. The new reader independently verifies all hashes and Git blob identities before importing `bundles`, then verifies the actual imported paths/bytes of `bundles`, `common`, `schema`, `contracts`, and `run`. Original validators remain unchanged.

`--shard-reports` contains exactly the required24 named reports at `sXX/receipt-authentication.json`, each produced during the reviewed audit by the unchanged9539-byte original `receipt-only-authenticator.py` blob0c0701aee264452fd47730e7698c1b79136daef2. The report directory may also retain coordinator logs; only the24 exact report paths supply proof eligibility. The original shard reader takes its existing flat actual artifact metadata and checks all receipt members and raw source/proof/runtime/materialization records. Its code is not changed by this reader. The coordinator must preserve and bind its actual invocations, exits, streams, and report bytes.

## Exact gate and output boundary

The new final reader calls unchanged `bundles.authenticate_proof(..., assembly=True)`, `authenticate_environment`, and `authenticate_materialization`. It requires1472 raw final proof commands,44 compiler/kernel pairs,1314 named reports,1336 source inputs, five exact original literal contracts, and the exact1286-module same-run imported union. It reconciles all24 shard reports, all48 original receipt/object download metadata inventories, and the original final object's hash-index metadata. Whole-run totals are1676 compiler/kernel pairs and11010 named reports.

It does **not** call `authenticate_download`, `validate_bundle`, `import_bundles`, `package`, or `final_receipt.py`: those object-body operations require the actual original object bundles. Instead, it reconstructs the complete expected receipt and object member metadata from original shard manifests and compares the archived download records with actual API identities. The original record's `all_extracted_files_rehashed: true` remains attributed to the original same-run native job; the new reader sets `new_object_body_reauthentication: false`, `new_object_header_validation: false`, and `new_full_runtime_archive_or_binary_body_rehash: false`.

Successful status is `AUTHENTICATED_ORIGINAL_D2_DONOR_ROWS_RECEIPTS_NO_NEW_OBJECT_BODY_REHASH`, with `complete: true` and exit0. Every exception preserves a fresh failure report and original diagnostic stderr, sets `complete: false`, and exits1. Existing reports are never overwritten. `--require-pass` is an explicit orchestration option; failures are nonzero even when it is omitted.

Only the original D2 donor and rows1/4 receipt scope can complete. RegisteredH2, wholeErdos128, stock, publication and merge are explicitly excluded. The source commitf51b76cd5094565d00a3b5bfe40149cb6cbe7d4c is the original content-addressed materialization, not an assumed remote ref. Source authorship, prior46fb verification, and941d provenance review remain attributed.

## Focused offline tests

`test_final_receipt_reader.py` tests actual captured REST identity data, synthetic ZIP path/CRC/extraction refusal scenarios, duplicate JSON keys, and a genuine missing-input `--require-pass` reader invocation. It does not construct or claim a complete successful proof receipt. The temporary transport fixture pin exists only inside this separate test process and is immediately restored; production reader bytes and pins are unchanged. Raw missing-input refusal stdout/stderr/report are preserved alongside the25-case result.
