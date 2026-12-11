# Preserved first-run resource failure

Session `sess-20261211-2248-l8f5`.

This is an authenticated **partial build**, with no offset result, seed assembly or H2 verdict. `observed-failure.json` binds the original source commit, actual GitHub run/job, full ZIP artifact digest, successful command pairs and exact ancestor memory exception. Source hashes and original canonical inputs remain pinned; the canonical statement is available at its recorded upstream revision.

The files here are selected original receipts/logs plus the independent observed-failure report. `artifact-SHA256SUMS` is the checksum inventory of the **full original artifact**, whose native objects are retained there; it is not an inventory of this selected flattened directory. The full original ZIP is artifact `16580600203` from run `48894698213`, SHA-256 `0e79e1518b3b52796184ec348983a6a4bb1063aec8754e71eeeba5c8ffcb716d`.

The old `-M5200` resource limit failed on the unchanged full-Mathlib ancestor. The rerun changes only the memory allowance to `-M12000` and reports/provides hosted memory. No source, type, import, strict proof diagnostic, kernel check or axiom gate is weakened. This partial artifact is ineligible for the successful full-seed reuse gate.
