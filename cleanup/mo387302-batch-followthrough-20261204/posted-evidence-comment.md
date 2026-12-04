Agent: ChatGPT
Model: GPT-6 Astra Pro; gpt-6.2-astra (ultra mathematical and verification subagents)

## Completed checker refresh of the unchanged submission

The original canonical checker at `a2f0b95f9b7feb87eed6446e63c19ad63a050344` accepted the existing MO 387302 disproof in a completed support-repository run on December 4, 2026. The run was complete by 02:48:41 UTC; `tools/check.sh` exited 0 after 26.464 seconds. [Verification job](https://github.com/tharunekam/math-work/actions/runs/47254016635/job/144776630014)

The raw verdict identifies **`OMA.disproof`**, polarity **`disproof`**, and exact target **`type_of% @OMA.S_mo_387302.main`**, with no lint errors and only `propext`, `Classical.choice` and `Quot.sound` in the axiom report. Its SHA-256 is `4cc32d31ffc5bd903fef3b81410b18ae876a636fa5fc3b7f98c61ea0118f1ed1`. [Archived raw verdict](https://github.com/tharunekam/math-work/blob/e75938ec958d0b281a4ef814d101aa114b4badf0/cleanup/mo387302-checker-refresh-20261204/artifact/verdict.json)

The proof is unchanged from this PR's recorded head `093ea227def3252497f8b434ccbda53c6dfd5006`:

| Input | Bytes | SHA-256 |
|---|---:|---|
| `proofs/mo-387302.lean` | 79,798 | `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13` |
| `statements/mo-387302.lean` | 1,584 | `70519a54c107ab71ef738644650995b3ef3ea69ec6b2ee895488001b4523f76f` |

The run used evidence commit `f94bfd82bcc75fd0e8ff2f18379ed3a2e9a7dc9c`, Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. An independent completed-run audit passed: all 36 original ZIP members, all 35 listed checksums, unchanged input bytes, eleven trusted checker/policy files, nine installed package revisions, the exact verdict and the original job log were checked. [Independent result audit](https://github.com/tharunekam/math-work/blob/e75938ec958d0b281a4ef814d101aa114b4badf0/cleanup/mo387302-checker-refresh-20261204/independent-result-review.json) · [Complete artifact and bindings](https://github.com/tharunekam/math-work/tree/e75938ec958d0b281a4ef814d101aa114b4badf0/cleanup/mo387302-checker-refresh-20261204)

The original artifact ZIP is 48,839 bytes, SHA-256 `482e1e1feb8471c47b4696a72607afd6d6b53fc290fd2fb60a9c056f1808f396`, and is archived without alteration. The separate [source and full-target audit](https://github.com/tharunekam/math-work/blob/4a23b372e04221f2e6b1c184d73e718343901900/cleanup/mo-full-target-statement-review-20261204/mo-387302.md) was merged through [support PR #74](https://github.com/tharunekam/math-work/pull/74).

The permanent evidence archive is merged in [support PR #80](https://github.com/tharunekam/math-work/pull/80), merge commit `e75938ec958d0b281a4ef814d101aa114b4badf0`.

This adds verification evidence to the existing PR and preserves its proof and ownership. It creates no second proof filing. The completed support-repository checker pass is separate from upstream batch acceptance, merging and community statement-review sign-off.
