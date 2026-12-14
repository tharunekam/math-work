# Exact original row 722 proof and actual receipts

The separate row 722 job in [run 49247345910, attempt 1](https://github.com/tharunekam/math-work/actions/runs/49247345910/job/151508456733) completed successfully from input commit `7e8f70ef0c35c08696cbb637815cfa2b0e629ea9`. This packet preserves the authenticated generated proof and actual receipts for **ordinary base 13249, index 382, exponent 53**, owned by `h3_ordinary13249_row 722_segmented_9464`. Its acceptance is limited to that exact original row.

## Actual checked result

The run completed **69 strict proof commands**: compiler version, 33 source compilation and independent module replay pairs, and a separate axiom audit compilation/replay pair. Five earlier generation commands produced untrusted cursor data; every transition was subsequently proved by a kernel-decided segment.

The proof has **27 segments over 28 complete cursors**, ending exactly at `([], 0)`. All three independently written position/accepted/closed theorem types match the immutable original source. The original packed certificate, all state fields, original price/cache/configuration and four numeric guards are retained. All **50 named axiom reports** contain only `propext`, `Classical.choice`, and `Quot.sound`.

The unchanged limits were Lean `-M3500`, 3,500 MiB sampled **total process-group** RSS and 300 seconds per proof command. The largest recorded sample was **1,057,959,936 bytes**, across 685 recorded resource samples. Encoded instruction count is **840**; the original preliminary 714 diagnostic was explicitly corrected before generation. The generator used fuel 32 and an unchanged finite cap 256, discovering the complete-terminal segment count.

## Recoverable evidence

- `export/` contains all **314 reconstructed payloads**: 313 emitted text files and the complete manifest. All 516 chunks were separately decoded and verified by byte count, SHA256, Git blob and exact UTF8 roundtrip;111 empty payloads required no chunks.
- `transport.log` retains the full fetched job log, including its original initial BOM, byte for byte.
- `api/` preserves the fetched run/job data and normalized connector artifact metadata. Both the final run and row 722 job snapshots record terminal success; the earlier in-progress snapshots are retained separately.
- `frozen/` preserves all 18 authenticated bundle inputs, bundle manifest, activated workflow and request.
- `source-attachments.json` maps **29 unchanged Lean files / 92,867 UTF8 bytes** under `lemmas/E1052Session9464/Row722/` to their exact authenticated exports.
- `review.json` and `checks.json` record **1,891 core and 1,416 mathematical checks**. The cursor comparison used arbitrary-precision integers for all 3,173 compared natural fields, including the 802-digit initial instruction code.
- `audit-row722.mjs` preserves the same read-only helper/core/mathematical audit functions executed in V8. Running `node audit-row722.mjs` from a checkout repeats archive/source authentication without invoking Lean. That Node CLI was not executed in this audit.

## Provenance and limits

The actual manifest correctly states `source_commit: null`: proof sources were generated and strictly checked during the run, and are attached here afterward. They were not asserted present in the input commit. All source bytes preserve credit to Witeg and earlier contributors, f2f3, 7a76, b74a and this session's row adaptation.

The export indexes 37 native object members remaining in artifact **16732965189**. The ZIP digest is recorded as GitHub API metadata; this audit did not download or independently hash the ZIP or native object bytes. Each new module was replayed with a separate `leanchecker --verbose` process; this is not `--fresh` transitive replay. The row supplies no complete H3, root theorem, stock-checker, upstream-publication or leaderboard verdict.
