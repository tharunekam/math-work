# Runtime observations before executor replacement

This is a retrospective status record for session `sess-20261209-2356-bee2`, written from observed tool results and identified in-session reports. It is not a reconstructed raw receipt. Exact machine-readable details and pins are in `runtime-observed-status.json`.

## Accepted local checks

- The unchanged stock command `lake build Mathlib.Data.Nat.Prime.Basic:olean` exited 0 in 18.314 seconds and reported `Build completed successfully (608 jobs).`
- The three-import `MathlibRuntimeSmoke` module passed strict Lean compilation in 151.237 seconds and a separate `leanchecker MathlibRuntimeSmoke` replay in 94.730 seconds. The compiler used `-j1 -DElab.async=false -DwarningAsError=true`. Its theorem was `pinned_runtime_prime_seven : Nat.Prime 7`; its axioms were within `propext`, `Classical.choice`, and `Quot.sound`.
- The interface-only six-prime job exited 0 in 303.329 seconds. It bound 22 modules: 11 previously checked common modules reused with exact object/source binding, plus seven newly compiled/replayed Core modules and four newly compiled/replayed Mathlib-facing modules. It audited the standard-prime `six_prime_residual_mem` interface. The measured child peak was 1,653,732 KiB. This mode made no full numerical classification claim.

The interface receipt SHA-256 reported by index was `fc85032be2207d9aca648374103f3a6eee03c18928830d5720eb5ca37c369fa5`. The raw receipt is not reproduced here.

The separate checker process uses the pinned Lean kernel implementation. It is not an independently implemented verifier. Ordinary `leanchecker` checks the target module's new declarations, so the workflow replayed individual modules or reused prior hash-bound acceptances.

## Runtime and cache integrity

The runtime was Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The official release archive SHA-256 was `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. Mathlib was pinned at `0df444a360eaa60ab8c11dca51a86af692955474`; canonical FormalConjectures was `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

All 15 facets for the 773-module minimal cache were restored: 11,595 files and 788,847,070 logical bytes. This included private/server objects, IR/signatures, generated C, interface files and Lake metadata. The stock Lake build recomputed one small FastInstance hash metadata file; those metadata paths remained writable. Missing toolchain IR signatures and leantar from an earlier extraction were restored from the authenticated official archive before the successful checks.

A complete 8,690-module stock-cache measurement recorded 443,418,400 compressed bytes, 130,350 artifacts and 6,758,490,177 logical artifact bytes. This was a byte-level preparation result, not a full Mathlib or stock-problem acceptance.

## Space recovery and executor loss

A first sealed holder moved 268,678,404 bytes across 184 files into RAM. A later same-namespace holder moved another 402,725,502 bytes across 1,093 files, releasing 404,926,464 disk bytes. Every moved file matched its recorded SHA-256 before migration and through its live path afterward; all memory files had seals 15. The original broker queue remained usable. Immediately afterward, free disk was 334,704,640 bytes.

The initial RAM-only full refetch later failed on ENOSPC while writing a small status JSON after authenticating 3,584 archives. No native cache path was changed by that refetch. Its restart did not complete before executor replacement.

The old session then reported `executor key changed during session recovery`. The old workspace and both memory holders became unavailable. A follow-up shell had no persistent workspace mount; its apparent root capacity was an ephemeral tmpfs. The old cache links must therefore be treated as unavailable. No final classification or original four-target stock acceptance is claimed here.

## What remains recoverable

The last curated runtime bundle was observed as 24 files / 88,401 bytes, with manifest SHA-256 `2b396e4226da09a282cc7eb32ac39c761d76e08c13deebd6e17812a0c179ed4f`. No full bundle text was recovered from the function-store keys checked, and no stored key for its exact bytes is available in the retained runtime context.

This document preserves observed values and their limits. It does not supply missing source, proof objects, raw logs, full file manifests or receipts. Previously persisted copies must be recovered and rehashed separately.
