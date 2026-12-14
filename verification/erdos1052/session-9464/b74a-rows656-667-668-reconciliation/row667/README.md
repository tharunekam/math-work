# Original row 667 proof and receipt attachment

This packet authenticates and preserves the existing work of session `sess-20261214-0559-b74a`. Reconciliation session `sess-20261214-0558-9464` owns only the narrow receipt/source attachment claim at `2a558bca4fa8aa21496ed00994e6dd5bf467ed8f`. It does not rerun Lean, alter a proof, edit a common assembly, or change the original controls.

## Authenticated result

GitHub run [49232630537, attempt 1](https://github.com/tharunekam/math-work/actions/runs/49232630537), job [151459921972](https://github.com/tharunekam/math-work/actions/runs/49232630537/job/151459921972), completed successfully from input commit `bbe2747430151940b2d69afb0a8ab9116a577c22`. The exact original packet is **667**, ordinary base **23021**, list index **770**, search exponent **53**.

The run records 59 successful proof commands: compiler version, 28 strict source compilation/independent module replay pairs, and a separate axiom audit compilation/replay pair. Five earlier generation commands produced untrusted data. The proof uses 22 kernel-decided segments over 23 complete cursor values, ending exactly at `([], 0)`. All three independently written position/accepted/closed types match the immutable original source. All 45 named axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

The original limit was Lean `-M3500`, 3,500 MiB sampled **total process-group** RSS, and 300 seconds per proof command. The largest recorded sample was 957,747,200 bytes. This is the older b74a runner; its resource semantics are preserved exactly.

## Preserved evidence

- `export/` contains all 274 reconstructed payloads: 273 emitted text files plus the complete export manifest. Every byte count, SHA-256, Git blob, zero-based chunk index and UTF-8 roundtrip passed. All 482 chunks were decoded separately; 96 empty payloads required no chunks.
- `transport.log` retains the exact fetched job log, including its initial BOM.
- `api/` preserves run, job-list, and artifact metadata.
- `frozen/` preserves the immutable original row, three pinned dependencies, workflow, bundle manifest, pipeline and exporter.
- `source-attachments.json` maps the 24 unchanged b74a Lean files (61,044 UTF-8 bytes) into their original namespace under `lemmas/E1052SessionB74a/Row667/`.
- `review.json` and `checks.json` record the completed audit. The cursor audit used arbitrary-precision integers for all 2,033 compared natural fields; its 660-digit initial instruction code was never parsed as a JavaScript Number.
- `audit-row667.mjs` preserves the same read-only audit functions executed in V8. Running `node audit-row667.mjs` from a repository checkout rechecks archived payloads, attached sources and receipts without invoking Lean. That Node CLI was not executed during this reconciliation.

## Provenance and limits

The source manifest correctly says `source_commit: null`: the 24 proof files were generated during the original run, strictly checked there, and are attached now. The original source at `61fa3e91347285df3e135ed9ecc204f34b9a0f56` is preserved unchanged. Mathematical authorship of Witeg and earlier contributors, f2f3's residual/cached-adapter results, 7a76's segmentation method and b74a's row certificate remain attributed in the sources.

The authenticated export indexes 32 native objects that remain in artifact **16724379479**. The ZIP's GitHub API digest is recorded as API metadata; this reconciliation did not download or independently hash the ZIP or native object bytes. Each new module was replayed by a separate `leanchecker --verbose` process, without `--fresh` transitive replay. This row proof supplies no complete H3, root, stock-checker, upstream-publication, or leaderboard verdict.
