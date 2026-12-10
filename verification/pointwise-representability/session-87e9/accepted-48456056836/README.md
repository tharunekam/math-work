# Verified 88-theorem conditional research closure

[Run 48456056836](https://github.com/tharunekam/math-work/actions/runs/48456056836), job 148844296873, passed the source-bound compilation, named axiom audits and fresh kernel replay for all 5 modules at exact commit `c77a51f6a13e4a6907c79de75e692511befff693`. The [raw receipt](receipt.json) records all 26 command exit codes, original arguments, source identities, compiled-object hashes and 88 named theorem reports.

This is an accepted **conditional research closure**. It does not establish the registered conjecture or upstream checker acceptance. The outstanding semantic inputs and scope are stated in the [original manifest](committed-manifest.stdout).

## Original evidence

[artifact.zip](artifact.zip) preserves the complete original 5,554,249-byte GitHub artifact with all 82 files, including compiled binaries. Every one of the 69 original text files is also mirrored byte for byte. The [archive index](archive-index.json) records every file's byte count, Git blob SHA and SHA-256. The complete original [Actions job log](actions-job-148844296873.log) is also retained.

| Item | SHA-256 |
| --- | --- |
| Original ZIP | `ee832657baae5a414b5f4276a1da4d19ae93db00cd513004e468a39735608225` |
| Raw receipt | `c513ea72df7f184612ddba2dc1e2c3ec5c7cd9055e433666f6d4b5d0ea1e3c05` |
| Exact source manifest | `63d923d6ba2afa29c3606e3ad72a7f1fd60b2b0f51a63ed87b6c6d0353810aa7` |
| Verification script | `2a23f6e77cca672fd2695dc2cd640d252d6e74e09c508e9c8a9b0dea08d1c686` |
| Workflow | `c6d155953cd665de23de9bf2bfa5ab2c32f7eb00c1b5023191b674e4bd3c9e08` |

## Module results

| Module | Public theorem names | Named audit | Fresh replay |
| --- | ---: | --- | --- |
| `lemmas.SunDigitPeelingA639` | 9 | [passed](named-axiom-audit-1.stdout) | [passed](fresh-kernel-replay-1.stdout) |
| `lemmas.SunDigitPeelingCompositionA639` | 9 | [passed](named-axiom-audit-2.stdout) | [passed](fresh-kernel-replay-2.stdout) |
| `lemmas.SunPeelingIteration87e9` | 31 | [passed](named-axiom-audit-3.stdout) | [passed](fresh-kernel-replay-3.stdout) |
| `lemmas.SunPeelingCertificateA639` | 15 | [passed](named-axiom-audit-4.stdout) | [passed](fresh-kernel-replay-4.stdout) |
| `lemmas.SunPeelingSchedule87e9` | 24 | [passed](named-axiom-audit-5.stdout) | [passed](fresh-kernel-replay-5.stdout) |

The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. Lean 4.33.1 and its fresh kernel checker were pinned to the exact official release. All checker flags and diagnostics are preserved without filtering.

Session: `sess-20261210-010820-87e9`.
