# W390 verifier recovery

The cache audit identified a stale-object reuse sequence. A previously successful source could leave its cache record behind while a later failed audit or interrupted compile replaced the corresponding object. Reverting the source could then reuse that old success record with different object bytes.

Cache reuse now requires the SHA-256 of the actual compiled object to match the cached identity. Entries created before this field was added rebuild once. Cache updates write a temporary file and replace the prior JSON atomically. The nine regression cases cover unchanged reuse, failed audits, interrupted compilation and auditing, modified objects, legacy entries, interrupted cache replacement, cached warnings, and UTF-8 diagnostics from a real child process.

The six receipt-publication tests cover exact bytes, Unicode failure diagnostics, missing files, missing configuration, incorrect remote identities, and transport failures. The Windows and Linux module workflows run both suites before installing Lean. Their native fixture transcripts are pending.

The Windows and Linux module jobs can publish interim checker receipts as Git blobs in the working repository. The workflow records each verified blob identity in its artifact name, which permits retrieval while the same runner continues research checks and revision repairs. A publication failure remains visible in the step outcome and the artifact's `unpublished` suffix. Archive uploads continue, and the existing compiler-outcome rule determines proof-check failures.

The earlier reader workflow targeted the first Windows compiler archive, whose Python decoder failed before producing its module receipt. Its completed failure log is preserved under `receipts/47581688034/`, and the obsolete reader workflow is removed.

The registered proof still requires a complete kernel receipt and acceptance through the exact upstream checker.
