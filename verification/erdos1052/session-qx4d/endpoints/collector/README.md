# Endpoint receipt reconciliation

Session: `sess-20261214-0559-qx4d`.

This inert, standard-library Python collector reconciles the two independently executed endpoint research gates from [run 49226307819](https://github.com/tharunekam/math-work/actions/runs/49226307819). It does not execute Lean, change workflows, publish anything, or assert an official upstream stock-checker verdict.

The accepted activation is `7c834556234896b3bf9144da82a187afb7f37d5a`. The two required lanes are:

| Module | Job ID |
| --- | --- |
| `UnitaryEndpointExclusions` | `151439438199` |
| `UnitaryNextSeedBounds` | `151439438558` |

Both must finish successfully with the same reviewed request, source identities, compiler binaries, dependency pins, newly compiled native objects, literal eight-type audit, and allowed-axiom reports. One successful lane does not complete the gate.

## Obtain original inputs

Save the original responses from authenticated GitHub API reads as UTF-8 JSON, without a connector wrapper:

- `GET /repos/tharunekam/math-work/actions/runs/49226307819` → `run.json`
- `GET /repos/tharunekam/math-work/actions/runs/49226307819/jobs?per_page=100` → `jobs.json`
- `GET /repos/tharunekam/math-work/actions/runs/49226307819/artifacts?per_page=100` → `artifacts.json`

Save each complete job log from its corresponding authenticated GitHub job-log download. Keep the original timestamp prefixes and bytes. A displayed excerpt, manually reconstructed log, HTML page, or interleaved workflow log is insufficient.

Read `verification/erdos1052/session-qx4d/endpoints/gate/request.json` at the activation commit, preserving its exact bytes. Its SHA256 is `a3e55a5e3899a95c3d9171c2abedecb38ceedbe1d813f297c635f76bbd587125`.

Optionally download each artifact ZIP through the GitHub artifact-download endpoint using the artifact IDs from that run's response. Use the untouched ZIP bytes, not a repacked archive.

The collector makes no network calls and cannot independently authenticate where local API/log files came from. Its report explicitly records that origin limitation and hashes the supplied input files. The operator must preserve the authenticated retrieval provenance. With ZIP inputs, the collector additionally binds the actual ZIP to the API's exact SHA256 digest and size.

## Run

Python 3.11 or later is sufficient. From the repository root:

```bash
python3 verification/erdos1052/session-qx4d/endpoints/collector/reconcile.py \
  --run-json run.json \
  --jobs-json jobs.json \
  --artifacts-json artifacts.json \
  --request-json verification/erdos1052/session-qx4d/endpoints/gate/request.json \
  --job-log UnitaryEndpointExclusions=endpoint.log \
  --job-log UnitaryNextSeedBounds=next-seed.log \
  --output-dir reconciled
```

Add either or both optional arguments to authenticate the corresponding artifact bytes:

```text
--artifact-zip UnitaryEndpointExclusions=endpoint.zip
--artifact-zip UnitaryNextSeedBounds=next-seed.zip
```

Use a new output directory for each collection. Retain the original API JSON, logs, and ZIPs alongside the generated report. There is no need to extract native files or rerun Lean.

## Checks and limits

The collector pins the run, attempt, activation SHA, workflow, job IDs, source manifest, verifier script, original endpoint source revision, canonical R1, Formal Conjectures, nine package revisions, and Lean 4.33.1 commit. It requires successful runtime setup, proof-checking, and artifact-upload steps.

For each lane it reconstructs the exact receipt and audit bytes from the driver's delimited log blocks, checks their byte counts and SHA256 values, compares all separately printed command records, and checks the final command/object summary. Duplicate markers, duplicate JSON keys, truncated blocks, mixed records, and missing framing fail reconciliation.

The receipt must contain exactly 26 successful commands in the original order: Lean version, Formal1052 build, 22 source compilations, the original literal audit, and the assigned original `leanchecker --fresh -v` target with its 7200-second limit. It also requires unchanged before/after source and runtime identities, unchanged staged sources, all 54 new native object parts, the exact eight audit theorem names, and eight distinct axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`.

The original literal audit is bound by exact SHA256 and Git blob, as are all compiled sources. Pretty-printed audit messages additionally retain the original unitary-perfect predicate and the unique-53 biconditional. The source hash, successful original audit command, and pinned verifier bind the full literal theorem types; a shortened matching substring alone is not treated as an independent signature proof.

Without ZIP inputs, command streams and native object bodies are represented by authenticated log receipts only; their actual bytes have not been rehashed by this collector. This limitation remains explicit in the output.

For each supplied ZIP the collector:

- Checks exact API ZIP size and SHA256, all 84 expected members, and every member's bytes and SHA256.
- Requires the archived receipt, request, and audit stdout to match the log/input bytes exactly.
- Rehashes all 22 Lean module sources, the unchanged literal audit source, and the Formal1052 source against their pinned SHA256 and Git blobs.
- Checks all 52 real command stdout/stderr streams, original warning policy, runtime version, dependency pins, and the fresh-replay acknowledgement.
- Verifies the compressed native archive hash, then streams and rehashes all 54 native bodies against the receipt. Missing, duplicate, unsafe, nonregular, extra, or changed members fail.

The collector never claims to have rerun the kernel or authenticated a downloaded runtime binary independently. Runtime binary digests come from the reviewed driver's before/after snapshots; both independent lanes must agree. The source proving trust is unchanged. The registered Erdős 1052 parent remains outside this endpoint gate.

## Outputs and failure handling

`reconciliation.json` records input hashes, actual observed statuses, errors, per-lane checks, and the explicit scope limitations. When parsing succeeds, each lane's exact `*.receipt.json` and `*.type-axiom.stdout` are preserved. Supplied ZIPs also produce `*.artifact-verification.json` containing every ZIP/native member's byte count and SHA256.

Successful statuses distinguish:

| Status | Actual bytes checked |
| --- | --- |
| `PASSED_LOG_RECONCILIATION` | Both complete logs; neither ZIP |
| `PASSED_MIXED_RECONCILIATION` | Both logs and one ZIP |
| `PASSED_FULL_RECONCILIATION` | Both logs and both complete ZIP/native archives |

`full_artifact_authentication` becomes true only for the third status. Every successful status still has `official_stock_verdict: null` and `upstream_submission_or_merge_claimed: false`.

Exit 0 means the supplied evidence reconciled in the declared mode. Exit 2 means the observed run is still pending/in progress. Exit 1 means failed reconciliation, failed execution, missing evidence, or malformed inputs. A failure never becomes success merely because an artifact exists. Raw log hashes and available failure receipt data remain recorded. Original local inputs are not modified.

## Focused synthetic checks

```bash
python3 verification/erdos1052/session-qx4d/endpoints/collector/test_reconcile.py
```

The tests use invented in-memory receipt/object data solely to exercise parser and rejection logic. They cover incomplete or mixed evidence, wrong source/session/module/result, a missing fresh-kernel argument, timeout despite exit zero, missing private objects, changed literal audit bindings, unapproved axioms, cross-lane inconsistency, and corrupt/missing/duplicate native bodies. Synthetic success is never stored or presented as Lean proof evidence. Actual completed-run artifacts provide the integration check.
