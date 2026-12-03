# Independent audit of the hosted finite-cover kernel result

**Confirmed. The owner’s pinned Lean compiler checked all 22 new theorem and guard pairs on the first attempt, including the finite minimum-cover recurrence.** This audit supersedes the pending-compiler status in the earlier source and packaging reviews. The mathematical statement applies at every base chromatic number at least two. The catalog’s asymptotic ratio assertion remains open in this work.

| Evidence | Independent check |
|---|---|
| Hosted run | Run 46377223843, attempt 1, job 141707486857. The owner Actions API records success at request commit 8627850e5c7257a87c354d81b166db699a57ccf0 on research/math-fleet/w02. Every listed step completed successfully, including compilation, axiom assessment, upload and the final gate. |
| Archive | Artifact 15356753517 belongs to that exact run and head. Its 40,884-byte ZIP has SHA-256 f498621bca5acf77ebaebc6826fb264b91ac22e2f0856f3adbd704c8e2a15b37, matching the API. Every one of the 17 ZIP entries passed its CRC and matched the extracted bytes. SHA256SUMS covered all 16 other files exactly once and every digest agreed. |
| Source and guard | Both byte streams match the independently reviewed files and their immutable Git objects at source commit e1d585000ec33e74361d9ae5f2bd62faabd5baea, the immediate parent of the request. The archived request matches the owner's exact dispatched bytes. Only the request file changed in the dispatch commit. |
| Compiled input | The unmodified owner driver rebuilt the exact 65,602-byte assembly with SHA-256 3e1c6e1f432e39e12b71a094adc31a8e7de33dde1405c81601f436340ce1b031. The 2,910-byte appended audit consists of 44 named axiom-print directives. The declarations, guard names, verification key, source blob, guard blob, workflow and driver hashes match provenance. |
| Compiler | The recorded lake env lean invocation targets that assembly in the pinned formal-conjectures checkout. Exit code was 0. The 600-second timeout did not fire. Before and after environment records are byte-identical, including Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. The complete recorded environment matches the previously checked 19-theorem run. |
| Axiom reports | The compiler log contains 44 actual named reports in the requested order, one per new theorem and guard. They agree with both axioms.json and result.json. Forty-two report propext, Classical.choice and Quot.sound, including the final recurrence and its guard. The independence-transport theorem and its guard report only propext and Quot.sound. |
| Verdict replay | The unchanged owner's validate_request, assembled_bytes, verify_provenance, parse_axioms and assess_helper checks all passed. The recorded helper result is identical to the replayed assess_helper result, and the unmodified gate returned 0. |

The independent replay reads the hosted invocation and its evidence from a scratch copy. A path adapter retains the original hosted path in the command comparison. The replay did not execute Lean locally. The hosted job performed the live compiler and dependency checks. This review compared both recorded environments with the pins and the previous verified run. The archived source includes the 19 old pairs, the added four anonymous definitional examples, and the 22 new pairs. The 44 named axiom reports correspond to the 22 new pairs.

The owner verdict marks the work as kernel-helper verification, with official catalog checking and catalog acceptance both false. The compiled theorem uses the literal finite minimum corresponding to the catalog definition. It gives the exact minimum of the joint base-order and independent-cover cost. It supplies no asymptotic estimate for that cost and establishes no novelty claim.

The machine-readable result is HOSTED_KERNEL_AUDIT.json. The provider metadata is in HOSTED_API.json. The local evidence replay can be repeated from the workspace root using the following command.

    python -B math_resume_round3/independent_review/audit_hosted_run.py

[Owner workflow run](https://github.com/tharunekam/open-math-agents/actions/runs/46377223843) · [Owner verification job](https://github.com/tharunekam/open-math-agents/actions/runs/46377223843/job/141707486857)
