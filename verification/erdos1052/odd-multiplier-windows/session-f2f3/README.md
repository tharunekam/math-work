# Existing signed filing reconciled — session f2f3

The live signed queue already contains both original sources: proof receipt [76223](https://lefttosolve.com/r/76223) and reduction receipt [76225](https://lefttosolve.com/r/76225), in envelope `f5f41f05943d2cf2ec4e3970`, received 2026-12-10T06:41:09.520Z. Both were **queued**, not merged, at the new observation on 2026-12-11. Their exact Git blobs and SHA-256 values match the original `session-91b7` candidate pair. The absence of a GitHub PR did not imply that the files were unsubmitted: `/api/pending` and `/api/queue` cover different channels.

The two new scoped claims are **COMPLETED for audit / RELEASED**. Preserve the signed original bytes and existing filing order. The prepared documentation-only derivatives are uncompiled and unsubmitted; they are represented by their minimal patches and hashes only as future diagnostic evidence. No new verifier workflow was launched and no new PR or signed filing was opened. Restart only on an observed rejection, required source repair, or a canonical landing to reconcile.

The original signed envelope also records the two proof files previously carried by closed PR #243045: cases 83 and 11, receipts 76221 and 76222. Their archived source blobs match independently. That PR is closed unmerged; its signed replacements remain queued. No new Lean acceptance or leaderboard change is asserted.

Raw endpoint evidence and exact source/receipt bindings are in `signed-priority/`. The parenthetical `accepted: 6` in the envelope is the intake count, not six proved or merged theorems. This session preserves the earlier mathematical authorship and all concurrent scopes.

## Earlier source-only review (historical preparation)

# Odd-multiplier source review — session f2f3

The independent source review passed for the two candidates in `lemmas/OddMultiplierF2f3/`. Each candidate differs from its pinned `session-91b7` source by exactly one deleted `!` byte in the sole `/-!` module-comment opener. Every other byte is identical. Imports, hypotheses, registered theorem signatures, proof terms and all original attribution text are preserved.

The reduction has 3,014 bytes and Git blob `cc290ae1ad6c0e18f3028deea0e8fa97dcf73e38`; the H1 proof has 118,731 bytes and Git blob `a549457f67ff8a67523922e7c0a911bfbf8576c9`. The source-manifest sizes and SHA-256/Git-blob identities were independently recomputed. Static scans found no `sorry`, `admit`, custom axiom declaration, `native_decide`, unsafe implementation override or `set_option`.

## Observed prior failure

[Run 48443787920, job 148802010640](https://github.com/tharunekam/math-work/actions/runs/48443787920/job/148802010640) returned a stock **accepted** verdict for the original reduction, with `OMA guard: ok`, no errors and only `propext`, `Classical.choice`, and `Quot.sound`. The surrounding harness then rejected one nonfatal duplicate-module-docstring warning produced in the generated submission. It stopped before checking H1. This was a harness warning assertion failure, not a Lean rejection of the reduction; no stock acceptance of the new pair is claimed here.

The full byte bindings, deletion offsets, import/signature comparisons, preserved credit lines and original reduction verdict are in `independent-source-review.json`. Fresh complete stock verification on the clean submission chain remains required before publication. The uniform upper-bound H2 and the Erdős 1052 root remain open.
