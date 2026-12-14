# Independent source review: row684 artifact reader

**Final v3 passes this bounded independent source review.** The reviewer read the complete reader and independently fetched all eleven frozen activation controls, plus the original `CellOrdinary4273.lean` at its original source commit. All thirteen direct identity/delta checks passed.

Reviewed source: **67,682 bytes**, Git blob `4893c2d304a6af45035e902bb31ccc9e45c3948d`, SHA256 `e304cbff1381494a7c2fc9bd8319e1a9a8d90aeed2fe4813358b6c6c73f42b73`. Independent API snapshot: blob `97dc6d7a59d368dc1c62c80ca8f89e5895aecc9a`, SHA256 `57dd94b7abdcee415f48196032318881f24a436ee062cdeb46ac948924a2bf94`.

## Finding and precise resolution

The earlier reader validated `ZipInfo.filename`, which can hide NUL truncation in an original ZIP entry name. V3 adds exactly one `orig_filename == filename` guard before those checks. Removing that line restores every byte of executed v2. No malformed entry was observed in the actual archive, and the exact full-ZIP digest was already mandatory. The genuine v2 pass remains historical evidence; it is not relabeled as a v3 execution.

No other blocking finding emerged from the complete source review. The exact original three public theorem signatures, complete cursor reconstruction, 29 source modules, 61 proof commands, 46 named axiom reports, 30 native objects, raw receipts/resources and source/runtime/checksum bindings remain intact. The reader cannot promote generated cursor data or CI status alone to proof acceptance.

## Narrow supplement and evidence limits

Only the known omitted hidden workflow may be supplemented. Its bytes must match the actual activation API result, fixed workflow pin, original export manifest and controller's unchanged tracked-file receipts. The missing archive member remains explicitly disclosed. No other missing file is silently supplied.

The reader does not claim receipt of the failed-to-download job-log frames or their end marker. It checks per-module `leanchecker --verbose` evidence and expressly makes no fresh transitive replay claim. Generated source provenance stays `source_commit: null`. Whole-H3, registered-root, official stock, publication and merge remain outside the conclusion.

The reviewer performed no row684 reader, Python, Lean or artifact-code execution, created no synthetic success data, and changed no source, claim or ref. Parent reported v2's actual119,247-check pass; final v3 still requires its separately recorded actual data-only execution and durable evidence readback.

Session: sess-20261214-0410-df99. Reviewer: root_kernel. Completed: 2026-12-14 07:56:56 UTC.
