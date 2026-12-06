# W390 verifier recovery

The cache audit identified a stale-object reuse sequence. A previously successful source could leave its cache record behind while a later failed audit or interrupted compile replaced the corresponding object. Reverting the source could then reuse that old success record with different object bytes.

Cache reuse now requires the SHA-256 of the actual compiled object to match the cached identity. Entries created before this field was added rebuild once. Cache updates write a temporary file and replace the prior JSON atomically. The nine regression cases cover unchanged reuse, failed audits, interrupted compilation and auditing, modified objects, legacy entries, interrupted cache replacement, cached warnings, and UTF-8 diagnostics from a real child process.

The six receipt-publication tests cover exact bytes, Unicode failure diagnostics, missing files, missing configuration, incorrect remote identities, and transport failures. The Windows and Linux module workflows run both suites before installing Lean. Their native fixture transcripts are pending.

The Windows and Linux module jobs can publish interim checker receipts as Git blobs in the working repository. The workflow records each verified blob identity in its artifact name, which permits retrieval while the same runner continues research checks and revision repairs. A publication failure remains visible in the step outcome and the artifact's `unpublished` suffix. Archive uploads continue, and the existing compiler-outcome rule determines proof-check failures.

The earlier reader workflow targeted the first Windows compiler archive, whose Python decoder failed before producing its module receipt. Its completed failure log is preserved under `receipts/47581688034/`, and the obsolete reader workflow is removed.

The registered proof still requires a complete kernel receipt and acceptance through the exact upstream checker.

## Native stock outputs

The Linux worker format binds the proof hash, worker commit, checker commit, command and Actions run. The ARM workflow also reports the native machine type. The Windows workflow records the checker digest, Python adapter fixture results, and the runner-local Git commit used for the one-file check. The validator hashes the original commit bytes and checks its sole canonical parent. Both the Windows and macOS workflows retain the full Lean JSON stream and rendered diagnostics.

The macOS receipt has no embedded run URL. Supply the original Actions ZIP and its GitHub artifact metadata to bind the run number and worker revision. The validator compares the required files in the ZIP with their downloaded copies. It uses the source, assembly and receipt hashes to bind the macOS proof. All three worker formats require the exact upstream H2 statement, a successful stock verdict, clean output and the allowed axioms.

The 22 new regression cases use synthetic platform artifacts and one genuine accepted H1 output for log parsing. Native execution of this suite is pending. The recovery workflow reads the 9a1e13c candidate binding from that immutable revision before checking its historical archive. [Validator](../verification/validate_stock.py) · [Native receipt formats](../verification/stock_platforms.py)
