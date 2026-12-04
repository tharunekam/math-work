# Checkpoint 02: kernel arithmetic and six candidate exclusions

## Verified numerical sublemmas

The local command recorded in verification/arithmetic/receipt.json succeeded with exit status zero under Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The source is lemmas/Arithmetic.lean, SHA256 bd169ac7f609774ee0ba31b1a002546f6c1beef22f6b47483ffc7a372a31858c. The complete stdout records empty axiom dependencies for all14 declarations. This checks six initial power divisibilities plus eight exact successor/collision divisibilities. It does not check primality or the unitary-perfect implications.

A first invocation without selecting the local toolchain failed before compilation; its original logs are retained under attempt-no-toolchain. The successful retry explicitly sets ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1.

## Candidate mathematical exclusions

Six Lean certificate candidates are now written, with explicit Lucas primality certificates where needed:
-7873: distinct successor primes13 and307 both force7.
-8513: a successor tree forces two distinct sources of7.
-8761: a forced successor has3 squared dividing its successor.
-9433: a forced successor has3 squared dividing its successor.
-9473: the initial prime1482388249878475515955261 has13 squared dividing its successor.
-9833: distinct primes2715677941 and3107183 both force19.

These implications have not yet been compiled with the pinned Mathlib/ancestor modules. They are candidates, not accepted target proofs. A hosted helper-only checker is being prepared.

## Exact target and remaining work

The original exact target remains IN_PROGRESS. The integrated source now splits its original existential11-case assumption explicitly, applies the six candidate exclusions, and contains five sorry placeholders for7321,7561,7817,7841,9497. This expresses five remaining mathematical obligations and is not a submission artifact.

The7841 chain alone is insufficient: its full known closure has no repeated non5 odd factor and uses only three of the four available factors of5. This corrects the initially promising direct-chain interpretation recorded in checkpoint01. Factor searches continue on exact Aurifeuillean cofactors with deterministic recorded GMP-ECM/P−1 runs. Bounded negative searches are not impossibility claims.

Status: IN_PROGRESS; official_checked=false; target_complete=false; submitted=false.
