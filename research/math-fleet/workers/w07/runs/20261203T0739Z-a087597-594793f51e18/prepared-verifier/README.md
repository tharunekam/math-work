# W07 single-proof verification

The branch owner can submit the four files below in one commit after acquiring the target and recording the intended source revision. Only a push that changes request.json on research/math-fleet/w07 in tharunekam/math-work starts the job. It has contents:read permissions, no dispatch or schedule, and no publication step.

| Repository path | Contents |
| --- | --- |
| .github/workflows/w07-official-check.yml | Workflow from the local w07-packet directory |
| research/math-fleet/workers/w07/verification/verify.py | Driver from the local w07-packet directory |
| research/math-fleet/workers/w07/verification/candidate.lean | Exact proof bytes for the registered target |
| research/math-fleet/workers/w07/verification/request.json | Actual target ID, pinned source, proof hash, expected lint identity and canonical prerequisite hashes |

The request has schema_version 1, target_id, checker_commit (40 lowercase hexadecimal characters), proof_sha256, expected_lint and canonical_inputs. expected_lint includes file, type, problem, theorem, target, imports, and prerequisite from the catalog and official lint. Use JSON null when the official linter has no prerequisite. canonical_inputs maps canonical statement and reduction paths to SHA-256 values. For a step, include the registered parent reduction. The job takes ancestors from the pinned upstream checkout.

The two checker invocations use the unchanged upstream linter and tools/check.sh. A dedicated Linux namespace has no network, reads a restricted set of filesystem mounts, clears the process environment, and drops all capabilities. The canonical checker, toolchain, formal sources and dependency packages are read-only to the proof process. The job records compiler identity, before/after pins, command lines and exit codes, raw stdout/stderr, the original official verdict, the source bytes and SHA256SUMS. Check the result, exact proof digest, guard, axioms and an independent review before deciding on publication. Each ephemeral runner uses one installation and an exclusive runtime lock. Dependency download runs from the fixed Formal Conjectures source before the proof is launched.

The previous successful run used tharunekam/math-work commit f242bdbdac3723b5d9cca11cf1ecc5bda5da9b85, Actions run 47052755983:

| Source | SHA-256 |
| --- | --- |
| .github/workflows/w10-recovery-check.yml | acc62736abd303d7ebe74e7a5a20fcaa6cfa88585dc40054191f27495d23cb66 |
| w10 pending-proof-check/verify.py | 94591ce6999db7cf7f6a67bece653ef7a24b9d40950174b7ddc65432c49fe7b9 |
| w10 pending-proof-check/request.json | 0e07c2ae44e109cf3076dfc71ba915c6a95aea79067696a5563db4f1f60606a7 |
| w10 pending-proof-check/inputs/runtime/elan-init.sh | a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53 |
| Original official tools/check.sh | 28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf |

The fixed runtime is Lean 4.33.1 at revision 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The driver checks the complete nine-package manifest. A reviewed change to the official checker or pinned runtime requires updating the reviewed hashes.

Fourteen local fixture tests covered request parsing, source identity, audit reports, and workflow scope. These tests do not execute Lean. The new hosted namespace bootstrap and complete Lean check must be observed on a real candidate and actual Actions run. There is no verification verdict for this new workflow yet.
