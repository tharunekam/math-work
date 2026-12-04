# Verification request for the unchanged MO 387302 disproof

This packet prepares one support-repository checker refresh of the existing MO 387302 submission. It does not change the proof, claim the mathematical problem, create another proof submission, or establish a new checker result. The intended support branch is `verification/mo387302-20261204` in `tharunekam/math-work`; the existing canonical submission remains [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310).

**Preparation record:** the parent reports that statement-review [PR #74](https://github.com/tharunekam/math-work/pull/74) merged at `4a23b372e04221f2e6b1c184d73e718343901900`, completing support task `OPS63`. The distinct checker-refresh task `OPS65` is claimed at control head `908d5146a9586be6985ade9dc9e5d777980d9e69`, run ID `mo-review-20261204`, generation 1, with recorded lease expiry `2026-12-04T04:05:18.710622Z`. The original `w02` problem ownership is retained. This preparation records no new Lean or checker result; the parent will recheck the live claim and existing PR before publication.

## Exact source and target

The candidate and prerequisite are copied unchanged from the recovered [immutable worker archive](https://github.com/tharunekam/math-work/tree/9cfa3f4cbc42e8423093957b7e927deb4cb5cafb/research/math-fleet/workers/w02/runs/20261202T0420Z-mo387302-lean). The archived December 2 official-check receipt is retained at `provenance/20261202-official-receipt.json`. It reports acceptance at checker revision `991d2fd66b0caef1b6b15f7a1b999abd31bd7412`; that historical result is not the proposed refresh's result.

| Input | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `inputs/proofs/mo-387302.lean` | 79,798 | `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13` | `b484307e75f0333c0fa455b5521ba1c58a18b105` |
| `inputs/statements/mo-387302.lean` | 1,584 | `70519a54c107ab71ef738644650995b3ef3ea69ec6b2ee895488001b4523f76f` | `249eb8342befa0abd40c8dda885e03a842af5fcb` |

The exact target remains `type_of% @OMA.S_mo_387302.main`; the submitted declaration is `OMA.disproof` with **disproof polarity**. It negates the uniform logarithmic estimate for every admissible dimension and real skew-symmetric input. The expected lint identity is copied from the archived MO 387302 verdict, including its `polarity: disproof`, theorem, import, prerequisite, and target.

The parent observed PR #179310 open at head `093ea227def3252497f8b434ccbda53c6dfd5006` around 02:17 UTC on December 4. The earlier target observation at CONTROL revision 1642 had no target lease, `publish_intent: reconciled_existing`, and existing `w02` ownership; the separate `OPS65` support claim does not transfer that ownership. A bounded inventory of 85 math-work Actions runs found no MO387302/w02 run. These are recorded coordination observations, not a claim that no other session can subsequently start a check. Refresh them before launch. This packet does not edit a target record or worker branch.

## Pinned checker and completed source preflight

The requested checker is immutable canonical commit `a2f0b95f9b7feb87eed6446e63c19ad63a050344`. At `2026-12-04T02:37:57.081105Z`, the parent completed an ordinary pinned shallow treeless Git fetch and Git-object inspection. The exact receipt is preserved at [provenance/canonical-preflight.json](provenance/canonical-preflight.json).

The eleven `trusted_checker_files` expectations were copied unchanged from the recovered W11 request at checker revision `f821b6aec5d23c700cd82c18e23908f4a8f1167e`, preserved at `provenance/w11-template-request.json`. The completed preflight confirms all of the following against the actual requested newer pin:

1. All eleven trusted checker/policy paths have the expected Git blobs.
2. The current registered statement has the archived statement's exact bytes.
3. There is no canonical proof at `proofs/mo-387302.lean`.
4. The canonical catalog still requires formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The full canonical source inventory also contains exactly one source for the normalized target module: `statements/mo-387302.lean`. The `verification_expectations` flags in `request.json` are now true and bind the receipt's path, timestamp, and SHA-256. This preflight establishes source and catalog identities, not compilation or kernel acceptance at the newer checker. The unmodified driver repeats its source, policy, catalog, and module-collision checks during the run and rejects any mismatch before invoking the official checker. It separately verifies the installed runtime and dependency identities.

## Driver, workflow, and runtime provenance

`verify.py` is an exact copy of the supplied official verification template, without edits:

- Git blob: `19033486cf2d715770470fe9f608583333422ede`
- SHA-256: `8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4`
- Bytes: 18,723

The archived installer is also copied unchanged:

- Git blob: `ab8c346be2d665b2c77a6eba0dc2338c43413a9c`
- SHA-256: `a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53`
- Bytes: 9,823

The workflow is adapted only for this branch, target, packet/workflow paths, run names, and pinned checker. It preserves the template's action commit pins, read-only repository permissions, exact evidence checkout, credential non-persistence, runtime installation checks, driver invocation, time limits, concurrency behavior, log preservation, and artifact upload conditions. The workflow runs only for changes to this packet or workflow on `verification/mo387302-20261204` in `tharunekam/math-work`. Publishing that branch with these paths can start the run; no dispatch is required.

The runtime expectations are copied unchanged from the W11 request:

- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Lean toolchain: `leanprover/lean4:v4.33.1`
- Lean compiler commit: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- Dependency manifest SHA-256: `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`

The request includes all nine package revisions. The copied installer downloads the official manager and logs its actual version; the compiler and package revisions remain independently pinned and checked. No installer, package acquisition, Lean compilation, or official checker was run during this packet's preparation.

## What a successful refresh must establish

The driver requires the expected proof and prerequisite bytes, unchanged trusted checker files before and after execution, exact installed runtime identities, passing official lint, exit code zero from the unmodified `tools/check.sh`, an accepted raw verdict for the exact declaration/target, and a final nonce-bound axiom report containing only `propext`, `Classical.choice`, and `Quot.sound`. It preserves the original verdict and command logs and produces a checksummed result directory.

Inspect the preserved raw verdict after the run. Confirm `polarity: disproof`, `decl: OMA.S_mo_387302.main`, and `kind: open` as well as the exact fields enforced by the driver. The unmodified template stores these additional expected fields but does not compare each separately in `inspect_lint`; it directly compares the theorem, target, import, prerequisite, proof path/type, problem, and obligation fields. This packet has not changed that behavior.

Archive the raw verdict, result, source/checker/runtime inventories, workflow identity, logs, and checksums before reporting a new result. A successful support-repository run establishes that checker pass at its recorded pin. It does not itself establish upstream batch acceptance, merge, statement-review sign-off, publication priority, or prize eligibility. Any follow-through should attach the new evidence to the existing submission and preserve its ownership.
