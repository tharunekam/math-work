# Failed Erdos1052 mod-3 H1 verification — attempt 1

The actual hosted run [46373841169](https://github.com/tharunekam/open-math-agents/actions/runs/46373841169) completed with **failure** at 2026-11-30T07:34:36Z. The unchanged official checker rejected the exact candidate with reason **does not compile**. This attempt is not an accepted proof.

## Exact source

- Target: `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H1`.
- Research source commit: `5e3c875119443bd1e3ba217b15247c4d7b1c6185`.
- Proof SHA256: `e29e2a62669165159e29c5d45f6166f202debc48dece422af9b9290937bfd52b`.
- Proof Git blob: `f3b875ca2812db3ecba07b31d016f971e7d2857e`; 1363 bytes.
- Registered parent reduction blob: `eafb101422076057818db4259acd1a3785e6e857`.
- Published driver and workflow match the separately controller-reviewed adapter. The original controller review SHA256 is `0666a6f07912da0a8293206679c76376c329eefb57874c5f73de48963540af5b`.

## Actual result

The full registered import chain built successfully (8992 jobs; build exit 0). Candidate compilation and the official checker each exited 1. Lean reported:

```text
OMASubmission_3329.lean:16:6: error: No goals to be solved
OMASubmission_3329.lean:22:6: error: No goals to be solved
OMASubmission_3329.lean:35:8: error: No goals to be solved
'OMA.solution' depends on axioms: [propext, sorryAx, Quot.sound]
```

The three `norm_num` tactics follow rewrites that have already closed their goals. A repaired candidate needs different source identities and a fresh hosted run. The forbidden `sorryAx` in this failed elaboration must not be interpreted as acceptance.

The independently inspected compiled file is exactly the published source followed by the expected root-qualified guard and axiom-report command. Its SHA256 is `deb0f2c2cf141b6f76eb64e6d8681506db5924d08a2f2b8a2162fefa40a7870d`. Byte identity of the guard does not establish theorem acceptance when compilation fails. The rejected finalizer correctly omitted acceptance-only `guard.lean` and `axioms.json` records.

## Preserved evidence

The downloaded original artifact is 22124 bytes, artifact ID `15356096096`, SHA256 `8eaec169bfe9fb3f6702e2afa452008056c3f1dd2d455ee50fca33e2078bfe1c`, locally computed Git blob `66a1d718b3496e3471ab5689ac083b5bdc16bb82`. All 20 entries in the original checksum manifest match the extracted evidence, with no extra unlisted files. The full original ZIP, all extracted evidence, actual complete job log, metadata and independently fetched published source are retained.

The independent audit completed 155 checks. It verified exact request and source identities, all runtime and checker pins, the five frozen reduction files, compiled bytes, failure exits, complete diagnostics, forbidden-axiom report and final rejection. Its verdict is **failure_confirmed**, with artifact-integrity verdict **pass** and proof verdict **rejected**.

Verification key: `6029b2407e84cfcb8f4f6216f2560f53577aa45db347f7a41e9e9f471811b03b`.

This candidate concerns only the universal mod-3/parity H1 for natural bases and exponents. This failed run closes no target. The reviewer made no remote mutation or local Lean invocation.
