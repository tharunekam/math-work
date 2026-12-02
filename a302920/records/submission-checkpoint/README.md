# A302920 submission checkpoint

**The complete private Lean proof passed. Canonical acceptance and merge remain incomplete.** This checkpoint records the verified result, every official attempt, and the remaining permission, resource and coordination blockers as of 2 December 2026, 13:00 UTC.

## Mathematical result

For every natural bound B, the private proof establishes a prime p > B for which no natural x, y, z satisfy p^2 = x^2 + 2*y^2 + 3*2^z. It also proves the literal negation of the recorded universal conjecture. No numerical exceptional prime is claimed.

Both final declarations passed Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`: exit 0 in 376.336 seconds, using only `propext`, `Classical.choice` and `Quot.sound`. The private source SHA256 is `8bfc0e6d3eacae3db804a6095a3b7a54b99469bb10e8b30c0c753ecc4c9cdfb3`.

The private file uses modern module/public imports and a literal statement guard. Its independent review verifies 524,070 consecutive mathematical bytes shared with the canonical candidate. The canonical submission must separately pass the unmodified official checker on its exact final bytes.

## Official attempts

| Attempt | Observed outcome |
| --- | --- |
| v1: earlier 523,775-byte candidate | Official JSON verdict `fault`. Lean exited 137 while building the imported statement. The submission proof was never evaluated. |
| v2: frozen 524,250-byte candidate | The exact canonical statement built at 12:13:01 UTC. The submission phase ran until system OOM activity caused the supervisor to stop its own session at 12:32:16 UTC, after 1,542.247 seconds total. No proof verdict was emitted. |
| v3: same frozen candidate | The 12:51:13 UTC preflight measured 4,472,032 KiB available, below the 5,242,880 KiB threshold. The checker never launched; no signals were sent, and the runtime lock was released. |

The v2/v3 candidate SHA256 is `99a5085118bc3e229d6dca3e2f1c99dbcbfa5ac06aba5e91050ac953cb53b16f`. The v2 compiler's loss of memory fields coincided with the OOM event, but the victim identity and child exit status were not captured. This must not be reported as an official rejection of the mathematical proof.

The unmodified checker snapshot is commit `03c3b16251a744b680ab72f0d9fbc6b77efbd45b`. GitHub read failures prevented confirmation that all tools remain current; the staged data include an older `extra2.json` snapshot. Original receipts preserve their historical observed-main fields. Do not relabel these snapshots as current upstream evidence. Preserve the v3 preflight receipt and use a fresh directory for any retry.

## Permission, ownership and publication

The exact authorized request was posted at https://github.com/twonth/missing-linnik-lean/issues/1. The 12:57:26 UTC read found no comments and repository metadata `license: null`. Permission remains pending. User authorization to ask does not grant redistribution rights to the dependency.

The last fresh fleet CONTROL head was read at 12:52:56 UTC. The 12:53:17 proposal changes only w06/A302920 records. GitHub confirmed its immutable tree, but the single commit request returned `ReadTimeout` without an ID. No branch update was attempted, and ownership was not acquired. Proposed generations 11/2 must never be treated as owned.

The reviewed public-source checkpoint remains local. This work has no canonical A302920 solution PR, accepted CI result or merge.

An hourly guarded continuation is enabled. Its concrete workspace access and execution of the submission workflow have not been confirmed. `A302920_CONTINUATION.json` is ready for that continuation. Before publication, it must freshly verify ownership and competing work, obtain compatible permission, complete the current official checks and use the documented batch route. Other sessions and their work must be preserved.

## Contents and limits

The archive contains private kernel receipts, the two final axiom reports, source digests, independent reviews, the mathematical argument, actual official outcomes, the owned retry supervisor and a resumable handoff. It excludes the private Linnik and combined Lean source, the full private compiler warning log, full fleet CONTROL snapshots, other workers' records, credentials and automation identifiers.

The mathematical argument draft and `private-kernel-pass` directory retain their original historical text. The bounded source-overlap review does not certify first discovery. `SHA256SUMS` records the digest of every member other than itself. This archive preserves verification and continuation evidence; it does not contain the private source needed for a self-contained rebuild.
