# A401368 H1: independent actual hosted-evidence review

**Verdict: PASS. The actual pinned official checker accepted the exact independently reviewed finite prime-pair proof.** The original archive, compiled bytes, root-qualified guard, actual exits and complete axiom report were inspected directly. This finding does not rely solely on a green workflow or the root auditor's result.

## Actual run and immutable inputs

| Role | Identity |
| --- | --- |
| Repository / target | `tharunekam/open-math-agents` / `oeis-a401368.R1.H1` |
| Proof source S | `8f56d37fb1fc16fc2dbe2923e6219d9d353e0f51` |
| Workflow/request W5 | `bbc8e3dd6fee1943beafac7c012c5c3ab2849ab6` |
| Actual run | `46416465412` |
| Actual job / attempt | `141840316491` / `1` |
| Actual artifact | `15378135338` |
| Archive size | 12698 bytes |
| Archive SHA-256 | `01905073b5377b20a845f38248e5174241279920b0825e23047b0f9700f26d8b` |

The controller authenticated the supplied run/job/artifact metadata and original archive under `run-evidence/a401368-metadata/`. I independently checked their local byte identities and consistency without a new remote read. Run and job name the same exact W5 and attempt; the artifact name, run ID, repository, head, size and digest match. S and W5 remain distinct.

The actual job completed successfully. Every required step, including the final **Require acceptance for the pushed proof** gate, succeeded. Only the cache-save step was skipped following a successful exact-cache restoration.

## Archive and compiled-source integrity

The archive contains exactly 22 unique safe regular payloads. ZIP CRC verification passed. All 21 checksum-manifest entries match and cover every payload except the manifest itself. The checks operated on the same in-memory archive bytes whose authenticated digest was verified; no member was extracted or executed.

The archived source is exactly the frozen 14848-byte proof, SHA-256 `c09a4265ff4ed9dc39c45f1d6574b30f527818a9354386fbe85b26e86a9fba49`, Git blob `65842044b6b04ae5b98dfe4f039916416050104d`. Its 298 explicit cases and both literal prime predicates were already independently reviewed; the compiled input matches those bytes without alteration.

The archived request equals the reviewed local request, SHA-256 `7a03ad173d58fab0a84e6615f323fe47c703794b02d171a72d779fadbaa80687`, Git blob `68e72f0a93f71d6eac6268eeae017dc78d008f30`. The key independently recomputes to `ab5aea77368948a9e1114eef7d997b1853ee7c503c45cb2ee84c5df6254f3c3c`. Validation and provenance join the same source, request, W5, run, attempt and key. The exact prerequisite is `reductions/oeis-a401368.R1.lean`, blob `0d9621adf0f84ae72d91086216217e3cf0d8537c`.

The actual compiled submission is exactly the frozen source followed by the checker-generated guard and axiom-print command:

```lean
example : _root_.OMA.R_oeis_a401368_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

All 14941 reconstructed compiled bytes match both the archived submission and the actual invocation's digest, SHA-256 `4beafd28205a5f914f507c7758a6b8408a28d80d44a94bfc77ad208c4687bf28`. The separate guard SHA-256 is `9c11b5ced170838e984d88dd88746ce267d278e8a51287c3b91f5f509c49ffae`.

## Actual compiler, dependencies and checker

Lean reports version **4.33.1**, full compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The complete actual environment JSON equals the previously independently audited A343411 environment byte-for-byte, including all nine dependency revisions and full Lean/Lake/Elan version strings. Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its manifest and catalogue hashes match the established pinned baseline.

The official checker commit is `e191f84ed55c2358d609a1160837cbc1397e06bd`. Each of its three recorded source-file hashes equals the frozen original value. The upstream verifier remains at `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, with unchanged verified file hashes. The actual logging wrapper's archived bytes also match the reviewed original.

The owner driver is exactly `8c108a7097f7c3c199faed3e6ba450e6867d5ccfb60cf1827b1a698f17f5a8cf`; the workflow is exactly `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`. These match the completed source/request binding and root's adapter review.

The setup log explicitly records restoration of the exact cache followed by compiler/dependency identity checks. The optional bootstrap `elan-init.sh` is absent on this cache-hit path, consistently with the actual workflow and environment verification.

## Actual exits, verdict and axiom report

| Operation | Actual exit code |
| --- | ---: |
| Original lint | 0 |
| Reduction/import build | 0 |
| Submitted proof compilation | 0 |
| Unmodified official checker | 0 |

The invocation records contain the intended reduction and actual `lake env lean` submission, the same pinned workspace and single-thread setting. Their timestamps are ordered within the actual job. Proof compilation ran from `2026-11-30T12:14:50.840876+00:00` to `2026-11-30T12:14:55.566776+00:00`.

The official lint and accepted verdict name the exact canonical file, problem, H1, theorem, import and prerequisite, with no errors or axiom bypass. The full actual proof log is exactly:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The official verdict, separate axiom record and final accepted result agree. Guard bytes were verified; only the three permitted axioms occur. The imported parent's existing `sorry` warning is present in the successful build log and was explicitly considered. The actual `OMA.solution` dependency report contains no `sorryAx`.

## Scope and retained evidence

This establishes actual hosted verification of the finite H1 for n = 3 through 300, with natural truncated subtraction, both neighbor alternatives, distinct twin/cousin roles and the exact equality `p + q = 2*n`. It adds no pair-ordering requirement. The prior @dogaozden credit and parent attribution to Ali Ashter remain preserved.

The detailed JSON records every payload hash, runtime pin and actual identity. The target-specific auditor and root `AUDIT.json` were not used to reach this independent verdict. No Lean rerun, archive-code execution, remote call, CONTROL mutation or publication occurred. PR `check-proof`, merge and coordinator acceptance remain separate gates; H2 and the unrestricted conjecture are not established here.
