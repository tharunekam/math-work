# Native row-interaction proof

Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) elaborated the complete assembled interaction proof with warnings treated as errors. All 28 named axiom reports passed. Standard output, empty standard error, exact command, compiler hash, source hash and resulting .olean hash are recorded. The process used the same released shared library as the executable's installation, rehashed before checking. Maximum reported resident set was 1876668 KiB.

The proof bodies and definitions match the auxiliary compilation. The single broad Mathlib import was replaced by ten explicit Mathlib imports from the project's pinned dependency, 0df444a360eaa60ab8c11dca51a86af692955474. This replay includes the rayless induction and the finite endpoint-list proof. The independent hosted job runs the umbrella-import version. The full PR check of all other source families is separate.
