# Completed checker refresh for the unchanged MO 387302 disproof

**The support-repository verification run completed successfully on December 4, 2026, at 02:48:41 UTC.** The original canonical checker at `a2f0b95f9b7feb87eed6446e63c19ad63a050344` accepted the unchanged proof from existing upstream [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310). The raw verdict has `polarity: disproof`, theorem `OMA.disproof`, and exact target `type_of% @OMA.S_mo_387302.main`. Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. [Completed verification job](https://github.com/tharunekam/math-work/actions/runs/47254016635/job/144776630014) · [Original verdict](artifact/verdict.json) · [Machine result](artifact/result.json)

The official checker exited 0 after 26.464 seconds; the result was logged at 02:48:34.5260099 UTC. Run `47254016635`, attempt 1, checked evidence commit `f94bfd82bcc75fd0e8ff2f18379ed3a2e9a7dc9c`. A separate completed-run auditor returned **PASS** after inspecting the original archive, all input and checker bindings, the installed runtime records, the raw verdict and the job log. This archive preparation did not run Lean again. [Independent result review](independent-result-review.json) · [Original job log](job.log)

This is supporting verification for the existing submission. It preserves the proof and its ownership. Support-repository checker acceptance does not itself establish upstream batch acceptance, merging, community statement approval or novelty sign-off.

## Exact source and target

| Input | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Submitted proof](artifact/inputs/proofs/mo-387302.lean) | 79,798 | `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13` | `b484307e75f0333c0fa455b5521ba1c58a18b105` |
| [Registered statement](artifact/inputs/statements/mo-387302.lean) | 1,584 | `70519a54c107ab71ef738644650995b3ef3ea69ec6b2ee895488001b4523f76f` | `249eb8342befa0abd40c8dda885e03a842af5fcb` |

These are the same proof and statement bytes as the [December 2 worker archive](https://github.com/tharunekam/math-work/tree/9cfa3f4cbc42e8423093957b7e927deb4cb5cafb/research/math-fleet/workers/w02/runs/20261202T0420Z-mo387302-lean). That earlier receipt reported acceptance at checker revision `991d2fd66b0caef1b6b15f7a1b999abd31bd7412`. The result above is the completed December 4 refresh at the newer, explicitly pinned checker. The existing upstream proof head remains the recorded source `093ea227def3252497f8b434ccbda53c6dfd5006`; this archive creates no second proof submission.

The declaration negates the registered universal logarithmic estimate. Its finite dyadic counterexamples occur in unbounded dimensions and supply the original real skew-symmetry, strict spectral-norm bound, triangularity and matrix-equation assumptions. The separate [source and statement audit](https://github.com/tharunekam/math-work/blob/4a23b372e04221f2e6b1c184d73e718343901900/cleanup/mo-full-target-statement-review-20261204/mo-387302.md), merged through [support PR #74](https://github.com/tharunekam/math-work/pull/74), explains the Euclidean operator norm and the exact theorem scope. That author-team audit is distinct from eligible community statement review.

## Preserved artifact and integrity bindings

The original Actions ZIP is preserved byte-for-byte at [artifact.zip](artifact.zip). Its 36 regular members are also preserved unchanged under [artifact/](artifact/). All 35 entries in the original [SHA256SUMS](artifact/SHA256SUMS) were verified; the checksum file excludes itself. The independent audit matched the ZIP's reported size and digest to the original job log. The [archive receipt](archive-receipt.json) additionally binds every extracted member, the original ZIP, the original job log and the independent review by SHA-256 and Git blob identifiers.

| Evidence | Bytes | SHA-256 |
|---|---:|---|
| Original ZIP | 48,839 | `482e1e1feb8471c47b4696a72607afd6d6b53fc290fd2fb60a9c056f1808f396` |
| Raw verdict | 562 | `4cc32d31ffc5bd903fef3b81410b18ae876a636fa5fc3b7f98c61ea0118f1ed1` |
| Original job log | 45,293 | `389b7546f373ad23d44389526a28118f9ba00ae5be447839a0133f3dfabad71d` |
| Independent completed-run review | 4,475 | `da4328ce414e5aa7a90a060d69b9012565ecebbf37bdc19822a4d4a90f561a37` |

The ZIP's Git blob is `c52e5ab6dba1b8a6b216dfde22e07e0798909572`. No original artifact member was rewritten or normalized, including carriage returns in logs. The request's preparation-time wording is retained as original evidence; `result.json` and `verdict.json` record the completed outcome.

## Verification method and runtime

The original request pinned the candidate and prerequisite bytes, the canonical checker, eleven trusted checker and policy files, and the runtime. The completed canonical source preflight confirmed that the newer checker had the same registered statement, no canonical proof at the submitted path, one source for the normalized target module, and the required Formal Conjectures pin. The verification driver then repeated its checks during the run. The independent completed-run audit confirmed the eleven trusted Git blobs before and after execution, unchanged proof and statement bytes before and after staging, passing official lint, and the accepted exact-target verdict.

The driver was copied without edits from the verification template: 18,723 bytes, SHA-256 `8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4`, Git blob `19033486cf2d715770470fe9f608583333422ede`. The workflow preserved pinned Actions, read-only repository permissions, exact evidence checkout, credential non-persistence, runtime checks and the original checker invocation. [Archived driver](artifact/verify.py) · [Archived workflow](artifact/workflow.yml) · [Original preparation record at the checked evidence commit](https://github.com/tharunekam/math-work/blob/f94bfd82bcc75fd0e8ff2f18379ed3a2e9a7dc9c/cleanup/mo387302-checker-refresh-20261204/README.md)

The checked runtime used:

- Lean `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Dependency manifest SHA-256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, with all nine installed package revisions matching the request before and after the check.

The raw lint and verdict also explicitly identify `polarity: disproof`, `decl: OMA.S_mo_387302.main` and `kind: open`. The final nonce-bound axiom marker differs from the December 2 record. The support workflow is limited to `verification/mo387302-20261204`; commits on the archival branch `cleanup/mo387302-checker-refresh-20261204` do not match that workflow's branch filter. Archiving this completed evidence therefore does not request another run of this checker workflow.
