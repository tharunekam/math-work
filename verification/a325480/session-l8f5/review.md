# A325480 original adaptive seed 25: independent source review

Session: `sess-20261211-2248-l8f5`  
Reviewer: `/root/math_target`  
Scope: immutable input identity, proof interfaces, dependency structure, and pilot-driver review. This review has not executed Lean and is not a compiler, kernel, or upstream acceptance receipt.

## Result

The independent input gate passes for all 56 original helper and seed modules and all four canonical ancestor files. It verifies their exact bytes, the 23 offset groups, all 71 offsets exactly once, the 7,784 recorded tree nodes, and the seed-25 assembly signature. No original source was modified.

The main proof-interface concern is addressed by a separate audit file: every public span is rebound to its exact `Covered 25 lo hi` type, with no `LookupSource` instance supplied. These bindings are then assembled into `Covered 25 0 71` and the exact canonical `A325480Modular.checkOwnerSeed 36 25 = true`. Each span and final assembly has an axiom-print request. This audit still requires Lean execution.

The seed-25 result is one of the ten seeds needed by registered hypothesis H2; it is not the entire H2 result.

## Immutable pin chain

Original worker commit: `09832ac96c2a434832747c8c992aa26eee8cfcbe` in `tharunekam/math-work`.

Original canonical ancestor commit: `54ddab419029031c1de5c349ec2b936d735af00b` in `lefttosolve2/open-math-agents`. This pin is recorded by the original worker workflow. The four files below were independently checked against both SHA-256 and Git blob SHA-1.

| Canonical path | Module | Git blob | SHA-256 |
|---|---|---|---|
| `statements/oeis-a325480.lean` | `OMAStatements.S_oeis_a325480` | `bd87d536a30ab2b4b87cc6dd861db80986a8301c` | `9b0a7953fd2605d21180524b7e48423015434534c2d2d2ddca7d9f4d6e113dbc` |
| `reductions/oeis-a325480.R1.lean` | `OMAReductions.R_oeis_a325480_R1` | `4cbf057059a6f2d5a3dbe92b688c61bfb37b3e8d` | `fdfdb29b546e9c14371e03bb873677e738b2036bd33f9a607d04b7900dfc8bda` |
| `reductions/oeis-a325480.R1.H3.R2.lean` | `OMAReductions.R_oeis_a325480_R1_H3_R2` | `2bff8a28cb590e031ab430bd820a8417b4790112` | `7ecedd6542f0694e15786bd70a5202dc3c244fd2165e2600cad363845f71f06b` |
| `reductions/oeis-a325480.R1.H3.R2.H3.R1.lean` | `OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1` | `4376db72da751ba00c011ce8fd40a835b8a4d086` | `6f43f53edae2c43a39cf3892786c3e392c9d39d41cf0cdaa065354ed9fd3c05c` |

The top statement keeps its original `import Mathlib`. The earlier worker closure changed this import to eleven narrower authentic Mathlib imports and recorded a different compiled-source hash. That historical hash is not evidence that the exact original source with `import Mathlib` was compiled. The present gate rejects the narrowed statement bytes.

The canonical statement includes the upstream unsolved `main := by sorry`. This is preserved as original context. New final theorems must have a recursive axiom audit excluding `sorryAx`; source identity alone does not establish this independence.

## Required worker modules

The seed archive contains exactly 47 modules: 23 `Owner36Adaptive25GxxData` modules, 23 matching `Result` modules, and `Owner36AdaptiveSeed25`.

| Original input | SHA-256 |
|---|---|
| `registered-offsets/local-dictionary/adaptive-seed-25.json` | `3f3535a04d5eac1a5ba5bad7892cf12195b2eeeda50ce6c815500c4bf113849e` |
| `registered-offsets/local-dictionary/adaptive-seed-25.tar.gz` | `46f91d1fcd6c10d2225a4b6610907911ada68b4c93d75b55aa0534d511fd9922` |
| `experiments/cofactor-oracle/oracle-family-checkpoint.tar.gz` | `db7fbb25e72ebc451314f4c4bb2d99a0cdce1242b334b740a2c76f51a3f21b56` |
| `experiments/coset-words/word-certificate-checkpoint.tar.gz` | `de9d945601f2a8012c1bce02c52ee0fea46e01f72a55e92c790d8487cac3eb77` |

The paths in this table are relative to `research/math-fleet/workers/w9061626/` at the original worker commit.

Nine additional modules are required. The six cofactors alone are insufficient for `Owner36LookupBlocks`.

| Module | Direct local import | SHA-256 |
|---|---|---|
| `Owner36CofactorSound` | `Init` | `0b1d06ebcb4787f9c8c5a85e5162004cd1d4c1a0bc5feee5786f5ee5c016f01d` |
| `Owner36CofactorPhase` | `Owner36CofactorSound` | `8a7213fb236a576ab74af41cda0efeded275b1c7856edfb015d45f5d6de0d052` |
| `Owner36CofactorRows` | `Owner36CofactorPhase` | `1946168def4a1f3dd8d807aa1b9c23c725c6c4a99146b961e01f784b127a9f28` |
| `Owner36CofactorEvaluation` | `Owner36CofactorRows` | `ade067507724214d353be003cd9dfbdd5ebba37ae49deda27f68e1afff2f1789` |
| `Owner36CofactorCertificates` | `Owner36CofactorEvaluation` | `574ed027b11d5c4649c5796923265eff6874aa906f9fa9404f28ebc8b408df2d` |
| `Owner36CofactorOracle` | `Owner36CofactorCertificates` | `7a7580c1ff22cf5938565fdada908c3f5bfa5eb072c4d88659f1ce4970aac5bc` |
| `Owner36OrbitWords` | `Init` | `532c858d48e3908d394628bc5372869b08f052eb83bc176ceef155ff46017be0` |
| `Owner36OrbitFold` | `Owner36OrbitWords` | `a1c4905fa6c6881b93b86fd04c60a946da95607f0ce7f1598221abbdf8a7d449` |
| `Owner36LookupBlocks` | canonical range module, `Owner36CofactorOracle`, `Owner36OrbitFold` | `ab19e61c8d00c4adaeb8b624b189dd225719a6181565e2f67985bab967bb00d2` |

The cofactor archive also contains several different source files sharing the basename `oeis-a325480.R1.H3.R2.H3.R1.H2.lean`. Flattening the entire archive would overwrite or ambiguously choose these files. Recover only the six exact cofactor members required above, as the reviewed pilot driver does.

All per-module identities, byte counts, and Git blob hashes for the 56 modules and four ancestors are recorded in `input-gate.json`.

## Assumptions and soundness chain

`Owner36Mask.Authentic o` is a proposition about successful dictionary hits, with three fields: correct normalizations, correct single-test masks, and correct pair-test masks. Missing rows return no certificate. `originalMember` also checks positivity, divisibility, canonical test membership, and equality to the canonical rank fields before transporting a row into an original prepared test.

Each data module proves its packed dictionary authenticity from three finite collections: certified rank-field laws, every normalization row, and every mask row. The concrete row batches use `decide +kernel`; `allAuthentic` combines these proofs and has no external proof premise in the source.

`rejectedChoices_sound` uses these authenticated rows to prove rejection by the canonical `checkedRanks`. `projected_sound` preserves inclusion of every live bit in canonical `stateMask` under an upper mask. A zero computed mask therefore forces the canonical mask to be zero. The recursive `checkUnder_sound` carries that invariant through all children selected by the canonical offset and validity predicates.

`DoneUnder` mentions only canonical `stateMask`, `siftMask`, and bit inclusion. `span` then covers every valid first-offset index in the given half-open interval. Consequently:

```lean
def Covered (i lo hi : Nat) : Prop :=
  span 36 23 [11,13,5,7,17,19,29,31] i lo hi
```

does not contain a dictionary or lookup instance. The dictionary appears in the checker and its soundness proof, and each result file supplies a concrete authenticated local `LookupSource` instance. The public conclusion remains dictionary independent.

The 71 private offset lemmas are literal `Covered 25 n (n+1)` results. Their span endpoints are an exact partition of `[0,71)`. `combineBlocks` and `seed_of` explicitly omit the lookup instance. Thus different groups' local dictionaries can be used in the same assembly without weakening the conclusion or requiring an unprovided common lookup hypothesis.

The final original declaration is:

```lean
theorem checkedAdaptiveSeed25 : checkOwnerSeed 36 25 = true := ...
```

The exact registered goal, however, is:

```lean
def H2 : Prop :=
  ∀ i < 35, 25 ≤ i → A325480Modular.checkOwnerSeed 36 i = true
```

It additionally requires the original seed results 26 through 34. The root's `Owner36RangeL8f5` assembly has the right signature and enumerates precisely these ten integer cases; its correctness still depends on compiling all ten imported results.

## Pilot-driver review and remaining execution risks

The reviewed `a325-harness/replay.py` request pins match the independently recovered sources, including the two helper archives and all four canonical blobs. Its data namespace construction is correct: `Owner36Adaptive25G00Data` becomes `Owner36Adaptive25G00.Owner36FullChecks`. A pilot success covers group zero, offsets `[0,4)`, and not the whole seed.

The driver checks exact source bytes before compilation, recursively builds local dependencies, records direct imported objects and `.olean*` sidecars, runs strict compilation and `leanchecker` for new modules, and checks final recursive axiom reports against only `propext`, `Classical.choice`, and `Quot.sound`. Canonical ancestors use default diagnostics and retain their original bytes. This distinction is necessary because the canonical statement includes the inherited placeholder and the original reduction has previously recorded tactic warnings.

Root identified one source-level audit namespace ambiguity before execution. An audit outside namespace `A325480Modular` must open the fully qualified private declaration and use its qualified type:

```lean
open private A325480Modular.checkOwnerSeed
  from OMAReductions.R_oeis_a325480_R1_H3_R2

theorem exact_seed : A325480Modular.checkOwnerSeed 36 25 = true := ...
```

The independent audit generator has been corrected accordingly, and the driver author was notified to use the same canonical pattern. This is a change to new audit code only.

No original Lean proof defect has been observed. Module documentation or other stricter warnings may surface under full Mathlib, but this review does not infer a required source edit before an actual diagnostic. Exact original bytes should be tried first; any later minimal change must have a separate original-to-compiled hash record.

## Reproduction and files

```sh
cd /workspace/scratch/a74350aa6dc4/a325-review
python3 check_seed25_inputs.py . \
  --canonical-root /workspace/scratch/a74350aa6dc4/a325-inputs/canonical \
  --write-audit Seed25L8f5Audit.lean > input-gate.json
```

Observed result: exit code 0, `STATIC_INPUTS_MATCH`, 56 worker modules, four canonical ancestors, `canonical_bytes_checked: true`, and `lean_verdict: null`.

Generated independent audit SHA-256: `46ef4026add7af3b26b8de86b5f1aee0df359933a3cbe5e2df9c21cc1a101b33`.

The gate is an input and interface check. Only the forthcoming Lean compiler and independent checker receipts can establish formal completion.
