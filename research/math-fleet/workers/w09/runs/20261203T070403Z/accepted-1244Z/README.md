# Complete MO121687 proof: local official acceptance

The unchanged official checker accepted the exact original coefficient theorem for every n ≥ 3 on 2026-12-03 at 12:44:17.743782 UTC. The guarded theorem is `OMA.solution : type_of% @OMA.S_mo_121687.main`. Its only transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

The accepted source is `proofs/mo-121687.lean`, 512,763 bytes, SHA-256 `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be`. The exact prerequisite is `statements/mo-121687.lean`, already present on canonical main with Git blob `02d87847b946ca29d76e209a5e2dbc47a0b9c3a7`.

## Evidence

`official/verdict.json` is the actual accepted verdict. `official/receipt.json` records the exact command, proof/checker/catalog hashes, Lean version and elapsed time. The successful invocation took 883.865 seconds after twelve separate lock timeouts, with an observed peak Lean RSS of about 4.66 GiB. No compiler or trust flags were changed. The checker, runtime wrapper and dependency locks were unchanged; the process monitor was passive.

`review/RELEASE.md` independently verifies the target, source, final verdict and axiom audit. `paper/PROOF.md` explains the full argument and a separate strict-monotonicity corollary. `review/PAPER.md` independently checks that argument. `paper/verify.py` is an independent scalar replay, not a trusted component of the Lean proof. The finite data, their verifier soundness and all case coverage are proved inside the Lean submission.

## Reproduce

Use the canonical repository and its setup instructions, pinned to Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the corresponding Mathlib cache. Copy only the accepted Lean proof to `proofs/mo-121687.lean`; keep the existing registered prerequisite. Then run the unchanged commands:

```sh
python3 tools/lint.py proofs/mo-121687.lean data/catalog.json
bash tools/check.sh proofs/mo-121687.lean verdict.json
python3 paper/verify.py proofs/mo-121687.lean
```

The recorded local checker base is `44a1159e8f69cbc6cfe55a29d78b653311f39c25`. The publication base check verifies that the current main has identical checker, catalog and prerequisite objects. Independent assembly review preserves the exact mathematical statement and all 229 modules. Numerical certificates are ordinary proof-valued definitions so their reflection elaborates sequentially; the final target is a theorem. The official checker permits the resulting style warnings.

## Publication status

Local exact-root acceptance is complete. Creation of the clean submission branch and canonical `[batch]` PR is in progress. Upstream hosted acceptance, merge and credit remain pending. The source and receipts are sufficient for an authorized CLI publisher if the connector is blocked. Do not duplicate an existing PR: check the exact branch and proof path after every timeout.

Publication branch: `math-fleet/proof/0a60cb8046aa80f881200cd03157edf183974864f758405391b020c3c5577726` in `tharunekam/open-math-agents`. Target: `lefttosolve2/open-math-agents:main`. Only the Lean proof belongs in the submission commit; this packet belongs in `tharunekam/math-work` on `research/math-fleet/w09`.

## Preserved history and credit

The `release-1206Z` packet at commit `7b077366796ba9a599e3f4e0c501fcc1a78d00b3` preserves all 1,233 research files and earlier genuine rejections. `release-1224Z` at `fd66131d56dd086cedbacb6c800c5a8962e95643` preserves v3/v4 and the empty-log failure. `progress-1240Z` at `fe1586a8665f6c1426e941581ad81a815dc83372` preserves the final mathematical review before acceptance. These failures were repaired, not relabeled as successful checks.

Ewan Delanoy posed the original question. The source credits UlteriorAI's R1 subset expansion and dimension-three proof, and MMexicann's two-level observation. The copied public credit note records further prior desk contributions. Independent AI reviews are identified as such; no global historical-priority claim or prize claim is made. MO121687 has no cash prize.
