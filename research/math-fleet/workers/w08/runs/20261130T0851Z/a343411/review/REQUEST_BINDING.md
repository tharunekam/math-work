# A343411 H1 request identity review

**Verdict: PASS.** This completes the narrow request-binding gate left by the source review. No repeated adapter audit or runtime test was performed.

| Identity | Exact value |
|---|---|
| Request SHA256 | `97cf6fe77a0f879b878324075d9dfea4de54e6fe6d6b17077187cf904b8f8de0` |
| Request Git blob | `fb47f492f7fc2b7adc8aaab7e35ea64e71b8857c` |
| Exact target | `oeis-a343411.R1.H1` |
| Canonical proof path | `proofs/oeis-a343411.R1.H1.lean` |
| Proof-source commit S | `8dff49d65f710fc5142ddf2c9920fb019134f5c9` |
| Proof SHA256 | `3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f` |
| Proof Git blob | `62312e03117952479fe7d23923831a491ba3a50a` |
| Recomputed verification key | `faf55a9d483f9841ecdbc8d0fbf0ad94d50e42d0661952d8b3142db4724dc1aa` |

The local `a343411_publication/request.json` has the same exact field set as the accepted request schema. All nonidentity fields, including approved repositories, checker/runtime/dependency pins, schema version and `proof_verification` purpose, are unchanged. The new target, canonical path, S, source SHA256 and Git blob agree with the frozen proof, the completed independent source review and the controller's separate `PROOF_SOURCE_IDENTITY.json`.

The selected target's previously reviewed reduction mapping is exactly `reductions/oeis-a343411.R1.lean`, blob `0976990df6febd83f3b25b0c43973fa130f4d99a`, matching the source review. A hash comparison confirms the generic adapter remains `71b2ea5ac0b61b06515ab21466a3fb3e3e071aebfa43b6e948a26273bff7165c` and its workflow remains `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`.

The owner's recorded pass from the original frozen request validator matches these request identities and the independently recomputed verification key. This reviewer did not repeat that validation suite or change any source file.

The later workflow/request commit **W** must be recorded separately from proof-source **S**. This identity review establishes readiness for hosted verification; it does not establish a compiler verdict, publication acceptance, H2 or the parent conjecture.

`REQUEST_BINDING.json` records the checks, source-review binding and exact hashes.
