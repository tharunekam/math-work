# Verified northwest-catalog semantics repairs

**All 21 modules and all 206 public declaration reports passed** in [run 47415052683](https://github.com/tharunekam/math-work/actions/runs/47415052683), checking exact source `740219730bfa272feaefa31bb848e4b493428077`. The [original checker receipt](receipts/run-47415052683/final-receipt.json) and [independent archive review](receipts/run-47415052683/review.json) are preserved here. [PR #172](https://github.com/tharunekam/math-work/pull/172) is the delivery for this bounded cleanup.

## Result

The saved-counter proof checks all 2,017 original clauses and transports their equality to the physical extension. The decoder proof verifies every bounded coordinate. The original owner's incidence proof is reused byte-for-byte. The saved-blocker proof checks all 662 original rows in 26 private computations and proves complete contiguous coverage; it compiled in 69.063 seconds. The numeric model proof, including `physical_holes` and `physical_missing_model`, compiled in 6.006 seconds.

All 206 requested reports appeared exactly once (91 new helpers and 115 baseline declarations), with only permitted axioms. No module failed or was skipped. All source digests, pinned dependency/runtime identities and pre/post canonical input bindings matched. The full run recorded no memory-limit or OOM events. Compilation plus the full fresh axiom audit took 258.904 seconds; actual peak memory was not recorded.

The raw receipt is 74,157 bytes, SHA-256 `e05e49e51a313a40acfed787cfe5989dcf81ecb5dee79c7b6e6d25dbbd28aa0f`. The independently downloaded 8,599,784-byte artifact ZIP has SHA-256 `296be4ce61f1e81371475451e63e000684d590f7d4d41808ab09e1886b5933f5`. Its exact source files and 206 raw compiler reports were independently checked against the request and final receipt. The complete proof sources and durable receipts are in this commit.

## Source and failed attempt preserved

This work continues merged [PR #168](https://github.com/tharunekam/math-work/pull/168), preserving the original catalog work and the owner's incidence proof from `7044b387a5f85a22cf7d50e7b1167f85bde3b1ea`. The initial [19/21-module receipt](receipts/run-47412235115/) remains unchanged. It records the first accepted counter/decoder/incidence repairs and the exact OOM/dependent-rewrite failures that the final revision resolved.

The [hosted packet](hosted/) remains byte-for-byte identical to the successful source revision. Its preparation records are historical; the actual accepted result is the receipt above. The [request](hosted/helper-request.json) and [central declaration audit](hosted/review/A214294IndependentHelperAudit.lean) preserve the original public statements, all raw rows, 21-module and 206-declaration gates, compiler/dependency pins, axiom policy and resource limits.

## Remaining parent work

This completes the scoped semantics repair. Full physical interpretation of the original saved-CNF prefix, the concrete complete RUP refutation and the A214294 root statement remain with their existing owners. This packet is a conditional-helper result; it is not an official target verdict or upstream root publication. [Owner coordination](https://github.com/tharunekam/math-work/pull/171#issuecomment-7422801264) records the boundary and reusable diagnostics. Start with [STATE.json](STATE.json) for the exact source, receipt and delivery status.
