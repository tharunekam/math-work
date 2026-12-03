# A267861: independent source and request binding

**Verdict: PASS.** The request binds the exact proof bytes already approved by the mathematical/static review to the controller-authenticated proof source S. No material mismatch was found. This is a local identity check; it does not establish hosted Lean success or repository acceptance.

## Distinct provenance roles

| Role | Exact identity |
| --- | --- |
| Proof source S | `5da563a78bda37670a3f61af7d41efb95687aa82` |
| Proof source base | `0359fcdc807047ee0eda3b5c83418506e3ac8874` |
| Statement and reduction source pin | `928164636c735a5132ef08cec16ae0d8703d8386` |
| Source branch | `research/math-fleet/w08-a267861-candidate-20261130T1119Z` |
| Exact proof path | `proofs/oeis-a267861.R1.H1.lean` |
| Proof SHA-256 | `ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd` |
| Proof Git blob | `1c6f715ec85b7a8e9df0353e81bf1a86770363da` |
| Proof length | 61377 bytes |

The controller's separate `a267861_publication/PROOF_SOURCE_IDENTITY.json` records exact source readback, the source branch and a one-added-file diff. Its SHA-256 is `d5598d2af3f13a2528c9007665564a02a2ff108d934092eeef9617aef45d490b`. The reviewer relies on the controller's authentication of those remote observations and independently recomputed the local proof's length, SHA-256 and Git blob. All three agree with the immutable mathematical review, whose JSON SHA-256 is `28736b87cd3829add16f171027f554dabf506ddcdcc9e25c3aabd57cb883aea8`.

This document adds the subsequently assigned S binding; it does not rewrite the historical review that correctly left S unassigned at its completion.

## Exact verification request

| Item | Independently recomputed value |
| --- | --- |
| Request bytes | 873 |
| Request SHA-256 | `84796a85c4d13e96ccc71954ed46100ced7ffb7ba03103e643b8d5e3b4881e87` |
| Request Git blob | `c63bf859696d6c6ecad7e17026021b8ca2273b48` |
| Verification key | `a252bf06449bc6e3ae2c6a3507fd6e974b2cae9d84061451b9f362dc99039449` |

The exact request field set matches the previously accepted request schema. The repository is `tharunekam/open-math-agents` for both proof and checker; the target is `oeis-a267861.R1.H1`; the path is canonical; the source commit, proof blob and proof hash match the source identity and completed review. The request ID is the expected `w08-a267861-finite-` prefix followed by S. Every nonidentity field, including all six dependency/checker/runtime pins, is unchanged from the accepted A343411 request.

The key was independently recomputed using the frozen original definition: canonical sorted compact JSON of the six pin fields plus `proof_path` and `proof_sha256`, then SHA-256. The key deliberately excludes S and the request label; the full request and separate source identity supply that binding. The owner's successful original-schema validation record agrees with every recomputed identity. Its SHA-256 is `3fae38913e583697c307352e056b21e63c9c4b14b3f2f1380ec2b429430f7f3b`; the frozen original verifier bytes remain `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c`.

## Selected driver and unchanged workflow

The A267861 driver SHA-256 is `776a479bf58b235f2a89d1c0c6e057d0fa473b6875bfd05456f881f79b01b45b`. Removing exactly the one added target-map line reproduces the previously reviewed driver byte-for-byte, SHA-256 `71b2ea5ac0b61b06515ab21466a3fb3e3e071aebfa43b6e948a26273bff7165c`. The selected mapping is exactly:

`oeis-a267861.R1.H1` → `reductions/oeis-a267861.R1.lean`, Git blob `4d38beda0ec0541fc844319e9b2cdffd5c7787d3`.

This is the admitted and independently reviewed reduction. No other driver byte changed. The workflow remains byte-identical to the accepted baseline, SHA-256 `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`.

## Scope

Workflow/request commit W is assigned at publication and must remain distinct from S in actual-run evidence. No W, run, job, artifact, kernel acceptance, PR acceptance or merge is asserted here. No remote call, runtime invocation or frozen-source edit was performed. Existing contributor credits and the finite H1-only scope are unchanged; H2 and the unbounded parent are not established by this binding.
