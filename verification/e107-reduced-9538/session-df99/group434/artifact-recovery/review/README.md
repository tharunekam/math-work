# Independent review: Group434 hosted artifact recovery

The concrete controller, request and workflow pass **92 static source and identity checks**, with no blocking finding. This review covers prospective recovery controls. It does not execute or accept a proof, rerun Lean, execute the artifact reader, or reconstruct any lost historical report.

## Exact reviewed controls

| File | Git blob | SHA256 | Bytes |
| --- | --- | --- | --- |
| controller | `061ab5ab668f55d10c93e9e8ffb6931c42ff1997` | `b7121d36f8a06d11f9c5905afe743b5b446eb2fceb1747b49da6912cba3f575f` | 23011 |
| request | `f0f8182f4169d83c6eaa7f5a2a561a214aabb53f` | `e11f9220d0b375e131250873a3d53589e67f1842f2705914aafdd4d1d35312eb` | 3203 |
| workflow | `6df86a1e38a1216c6f3818beb5164527e8dd3912` | `156aa9dceba79e1226c23e1aca7c6ccb0c1f69af0093c688127fb24f316e9d61` | 2790 |

The recovered reader at commit `f1c6e56fda9aafb0a65cc692eb2470fee0339aaa` is the unchanged 52,318-byte reader SHA256 `65e8cae4babf9433e00ae35ef7b33620a073fdae9c2cc54f48848e2d89e5c4d8`, Git blob `d95e27d55fb578828f57a4ad297474806f3ccb35`. All five immutable inputs and the unchanged 19,017-byte packager SHA256 `b3e5f88895ce1be719adc428cf6dee9dff9e30b7c7f18205b2ca388ab2b9e914` were independently reread and their identities recomputed. The original activation contains the pinned 40-file gate tree `58a9a01fe2204925da46c260d0304f61f9773d92` and the fixed request identifies ten candidate sources.

## What the controls enforce

The fixed original run is 49217935260 / attempt 1 / workflow 453023572 / job 151412630839 at activation `1e84f05dc7c38b3de5ba1bafa76d74f28912b297`. The exact original artifact is 16722225076, 41,453,490 bytes, SHA256 `0820b4002a7dcc93ad30643f536d70c310d6629b724a4f27bbd6c566e80787ad`. Fresh run, jobs and artifacts API responses are preserved as raw bytes. Selection and reserialization of the single artifact object are explicitly recorded.

The unchanged reader must actually exit 0 and report complete acceptance, zero failures, the exact 6 stock / 14 compiler / 14 kernel / 16 type / 28 axiom / 34 command / 102 stream / 109 trusted input counts, and false root/all990/publication/new-Lean flags. Only then can the unchanged packager run. It must bind the actual new report and exact reader/artifact, exit 0, and produce exactly the nine fixed regular files within 2 MiB each and 4 MiB total. These are prospective requirements; no new execution result is claimed here.

Only contents:read and actions:read are granted. The bearer is restricted to an exact GitHub API origin with redirects disabled. The storage download uses a separate unauthenticated HTTPS opener; its redirects are host-checked. The token is removed from subprocess environments, no signed URL is saved, and no shell tracing or environment dump is used. The original ZIP lives outside both uploaded directories and can never enter the nine-file frame export.

The normal result artifact is always attempted, including failure/bootstrap diagnostics. Successful framing emits one manifest, ordered numbered base64 chunks, and one END containing the canonical manifest SHA, total size and file count. File bytes are rechecked immediately before encoding.

## Required recovery readback

The connector decoder is a separate control and still needs its concrete review. It must require real recovery run/job terminal success and the reviewed workflow at the actual recovery head; exactly one matching BEGIN/END; the exact schema, nine-file whitelist and caps; canonical manifest hash; every unique chunk in order with consistent totals; strict base64; and each decoded byte count, SHA256 and Git identity. It must also validate the package's internal inventory/checksums and new actual reader-report/source bindings. Missing or truncated frames never count as a recovered success.

The controller writes FINAL.json before exporting frames. Therefore FINAL.complete alone is insufficient after an export error. Any such run must retain its failure or incomplete recovery status until a complete externally bound package is obtained. A package exceeding the reviewed caps also fails closed.

## Review method and limits

The reviewer read the entire 397-line controller, complete request/workflow, frozen reader interfaces and packager, and fetched the pinned action definitions. Byte identities and fixed contracts were independently checked in memory; exact static guards were checked with the included report log. Manual control-flow, token-flow and upload-boundary analysis complements those checks. No Python syntax process, CLI, Lean, workflow, ZIP authentication or package execution ran in this review because the executor is offline.

One initial review-harness check searched the entire workflow for the ZIP name prefix and accidentally matched the job name. It was corrected to inspect only the literal upload path block. That harness correction is recorded; the reviewed controller/workflow did not change.

This result permits the already authorized freeze/activation process for these exact bytes. Actual mathematical authentication remains pending the real unchanged reader run and durable complete evidence. Existing source authorship, all peer ownership, the frozen reader and all proof sources remain unchanged.

Session: sess-20261214-0410-df99. Reviewer: root_kernel. Review completed: 2026-12-14 07:13:42 UTC.
