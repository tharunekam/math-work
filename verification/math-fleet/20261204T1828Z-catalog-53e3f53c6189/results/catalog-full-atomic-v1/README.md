# Independently accepted complete catalog refutation

[Run 47422269576](https://github.com/tharunekam/math-work/actions/runs/47422269576), job 145353592077, checked the frozen source commit aa613ffbd9ef33b0ab94d2bd4fc0bbf2bb11e9e3. The complete request succeeded. The independent sharded reader then passed all 9 receipt gates and all 21 artifact, coverage and resource gates.

## Exact result

```lean
Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519
```

The original 56,519-clause catalog CNF is refuted by all 19,836 consecutive positive trace additions. Every step is a separately checked public declaration. All 78 bounded group summaries and the final root compiled.

The audit covers 19,927 unique declarations: 19,836 steps, 78 group summaries, the root, and 12 inherited declarations. There are exactly 20,005 raw reports, including 78 intentionally repeated group summaries in the final audit. Every one of the 78 group audits passed; the final audit has exactly 91 reports. There are no missing or unexpected declarations. All reported transitive axioms are within the pinned allowed set.

The eight inherited modules are explicitly labeled reused_verified, bound to their accepted prior evidence. Seventy-nine proof modules and 79 audit modules were freshly compiled. All 166 proof/audit objects, source snapshots, saved compiler records, stdout/stderr and required inventories were independently verified against the complete artifact. The resource review confirmed measured RSS, at most two Lean processes, exact calibrated caps and reserves, phase ordering, and completion within the compiler deadline.

## Evidence

- Exact raw receipt: 50,390 bytes; SHA-256 d926adb8aa624be0099aba9971917a9ce2c8770cd67ef250636f8f03e83f5ce7.
- Exact artifact: 79,979,777 bytes; SHA-256 484817499d0ef0730375db073be1bb6040991ef7b1f52a52cbbe09d28a70703d.
- The authoritative acceptance result is sharded-receipt-readback.json. The legacy fresh-only reader does not understand this mixed-reuse sharded schema and is not used to judge acceptance.
- compile-ledger.json, audit-coverage.json and required-declarations.txt preserve complete named accounting. artifact-integrity.json preserves the verified artifact member hashes. All 79 generated proof source files, 78 raw group-audit logs and 78 bounded group receipts are preserved here, with exact byte/hash indexes. The final 91-report audit is also preserved. Compiled binary objects remain in the hash-verified workflow artifact.

## Scope

This accepts the concrete catalog contradiction. It does not by itself derive the actual packing clauses or refute every exact-fifteen-hole packing. Physical-prefix closure, budget admissibility, the strengthened main CNF and remaining budget cases are separate obligations.

This request did not run the official full-target tools/check.sh. official_checked, full_root_accepted, and publication_ready remain false. No publisher-ready marker or target lease release is created for this helper result.
