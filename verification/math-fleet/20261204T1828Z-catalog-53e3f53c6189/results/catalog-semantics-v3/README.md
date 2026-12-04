# Catalog semantics v3: verified actual failed result

Run: https://github.com/tharunekam/math-work/actions/runs/47412713859
Source: 232516957d963249fbf49c7a90532dbdb1892476

The real request failed: 19 of 31 modules compiled and the successful-module audit produced 179 of the required 221 allowed axiom reports. The saved counter, physical incidence, and slot decoder passed. CounterCap3SavedReview completed in 7.21 seconds; CornerSlotDecodeReview in 2.00 seconds. This is partial helper progress, not full-target acceptance.

CornerBlockerNumericReview failed at line 89 when rewriting under a dependent Decidable instance. CornerSavedBlockerDataReview failed at line 1446 because Bool.and_eq_true.mp is not a constant in the pinned Lean release. Ten dependent blocker modules were skipped. These were elaboration failures, not timeouts.

The exact 84,250-byte receipt has SHA256 c079ce2c86e3478b1256064997dcf0d70b63eb1722d0c14c4cc03fbe59a40313. Independent verification passed for the downloaded 6,975,647-byte artifact ZIP, SHA256 5e0b61019d461d866e3a8862c90c700ce54763afe520be2956f16667307f904b, its exact console receipt, request/driver/shell, ledger and every source, compiler-log and compiled-object hash. Failed and skipped modules have no compiled objects. The acceptance reader correctly returns failure.

Exact retained records and the per-member hash inventory are committed here. Actions artifact 15883196098 expires 2027-03-04. The large reproducible artifact is not duplicated in Git. The evidence reader verifies downloaded bytes in memory and executes no Lean compiler.

Semantics v4 repairs only the two reported source errors; all other 29 module hashes and resource limits remain unchanged. Its hosted result must pass before whole-request acceptance.

official_checked: false
full_root_accepted: false
publication_ready: false
