# Hosted coordinator receipt codec repair

Repository: tharunekam/math-work.
Reviewed base: 5a0348fdd0cd991fcb8d39422594fd9aace34319.

The hosted coordinator still loaded the earlier integer-only receipt codec. Current CONTROL evidence can contain non-integral finite numbers, so a successful original-Python plan could fail receipt decoding. Workers w01 and w04 separately reported expired target-bearing leases which require the original full coordinator; this patch repairs the hosted route without changing that coordinator.

## Exact runtime changes

1. The workflow fetches the previously reviewed finite-number codec at commit 67ae198647636cb96013e3aeea4addfb8be1157d, path research/math-fleet/tools/coordinator_worker_finite_floats.js, Git blob 1a8dcde361b644acee921aaf57a7452836305a1c, SHA256 1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358.
2. The existing 68 receipt-reader tests are preserved, with four checks added for fractional evidence, exact preservation, rejected integral-valued floating tokens, and proposal tampering.
3. The test request is a read-only plan for the existing w03 generation 2 heartbeat. It replaces an old w01 request. A workflow plan never mutates CONTROL, and its proposal is not adopted by this deployment.

The original Python source remains at commit 67ae198647636cb96013e3aeea4addfb8be1157d, Git blob 065eb9ba371c29a2939d478e430c22b78ea36a1b, SHA256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0. plan.py, read_receipt.js and test_plan.py are unchanged. Repository and branch restrictions, GET-only requests, redirect refusal, source hashes, original plan/verify-proposal execution, strict receipt validation, freshness, and the separate external CAS and readback requirement are preserved.

The numeric extension accepts non-integral finite binary64 evidence with Python-compatible canonical bytes. It still rejects integral-valued floating tokens such as 1.0, signed zero, underflow to zero, and nonfinite values. This is not an arbitrary JSON-number relaxation.

## Validation and evidence

Local validation passed all 10 unchanged Python tests and all 72 updated receipt-reader cases. The unchanged baseline passes 68 cases with the old codec; the new fractional fixture reproduces the old codec's rejection. Independent review separately checks the exact workflow delta and preserves all 68 historical test names.

MANIFEST.json binds the original files at the reviewed base and the three proposed runtime files. The matching contents are available at the base commit and this commit. The included scripts and results document the local review workspace; paths in those historical scripts are not live repository entry points. Independent review and source hashes are frozen unchanged.

A successful hosted run must still be observed separately after deployment. Lease recovery, any CONTROL mutation, proof acceptance and catalogue completion are not established by these local tests or by this patch.
