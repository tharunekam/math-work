# A265733 R1 H1: exact finite-sieve proof packet

## Current state

Session `54d670a7c259` produced this isolated proof packet, coordinated in [math-work issue 24](https://github.com/tharunekam/math-work/issues/24). After the preceding w07 run released its lane, this session acquired w07 and the exact H1 target at 2026-12-03 09:08:05 UTC. The confirmed coordinator fences are worker generation 16 and target generation 1, run `w07-20261203-54d670a7-a265733-finish`, control commit `d5a7bcaa8eaad119def85d70cb8295f86b21ec6d`.

The complete Lean candidate is `proofs/oeis-a265733.R1.H1.lean`. Its SHA-256 is `9aac2ba772cb47a3283372f7db2d39926636d89ebd2c59e58c37a611beb3091b`, Git blob is `0021c5f02293ab3615a4fb18fe1ff93492c21642`, and size is 111,812 bytes.

**The unmodified official checker accepted this exact proof at 2026-12-03 09:05:27 UTC with exit code 0 and no errors.** The actual axioms of `OMA.solution` are exactly `propext`, `Classical.choice`, and `Quot.sound`. The raw verdict has SHA-256 `976b49135ed68008de91aa90240628dc653fb1b0408da3456fae95c223dc554e`; the complete receipt has SHA-256 `9e7b7fbfd84099cfa9f126239627f1662a4e06f48e3285eb518ae30cce9fe341`. Independent final receipt binding passed. Upstream submission and merge remain separate, outstanding stages.

[Internal handoff PR 27](https://github.com/tharunekam/math-work/pull/27) preserves the initial isolated contribution. The now-fenced w07 owner is integrating the complete accepted packet beneath `research/math-fleet/workers/w07/runs/20261203T0756Z-a265733-54d670a7-helper/` and preparing the documented automatic-publisher transfer.

## Exact target and prerequisite

- Submission path: `proofs/oeis-a265733.R1.H1.lean`.
- Import: `OMAReductions.R_oeis_a265733_R1`.
- Theorem: `OMA.solution : OMA.R_oeis_a265733_R1.H1`.
- Prerequisite: `reductions/oeis-a265733.R1.lean`, blob `98999fa5c80049f5c64c68126e25370ff4d65bf1`.
- Original statement: `statements/oeis-a265733.lean`, blob `b9c52701f2e2e3a2115724ef887cbef881409c39`.
- Prepared checker revision: `a863f1f4d19cd28d108a7c9d19934c556da2caff`.
- FormalConjectures revision: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib revision: `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1.

The registered H1 is a finite implication for lengths `4 <= n < 720`. The candidate proves the stronger inequality `a n <= 4*n` throughout that interval and consequently does not need the extra antecedent `4*n < bound n`. It does not prove the unbounded H2 or the full A265733 root conjecture. OEIS already reports stronger finite numerical results; this work formalizes the exact registered finite leaf.

## Proof and evidence

Every relevant prime is a repunit or differs from it at a single decimal position. A prime of at least four digits is coprime to the product of the 54 primes at most 251. The proof counts the repunit unconditionally and bounds the changed-digit candidates by their surviving position/digit codes. It intentionally overcounts leading-zero changes and uses image cardinality bounds rather than assuming a bijection.

For each of the 716 lengths, a concrete adaptive divisor of that fixed prime product gives a smaller computational sieve. Lean checks both the divisor relation and the finite bound with `decide +kernel`. The full product includes 2 and 5: omitting them makes the proposed bound fail at length 528.

The finite certificate is a single declaration containing 716 sequential closed kernel checks, followed by binary dispatch. The previous version with 90 top-level blocks was killed with exit 137 before a verdict; it is superseded. The complete final file, including the symbolic bound and all 716 cases, has now passed the official checker and its original-statement guard and axiom audit.

- `review/assembled-source.json` binds the independent source audit to the exact candidate hash.
- `review/adaptive-replay.json` records an independent direct-integer-gcd replay of all 2,329,506 changed-digit codes across all 716 lengths.
- `finite-dev/adaptive-moduli.csv` contains the audited adaptive moduli.
- `regenerate_finite.py` reproducibly regenerates `Finite.lean`; `--check` matched the saved certificate.
- `receipts/lint.json` is the repository's official lint result for the exact target.
- `receipts/20261203T083427Z/verdict.json` is the raw accepted official verdict; `checker-receipt.json` binds it to the unchanged source, checker, prerequisite and dependency pins.
- `review/final-binding.json` independently verifies the accepted receipt, the actual original-statement guard, the allowed axioms and the clean one-file submission commit.
- `Symbolic.lean` and `Finite.lean` are the assembly components; the self-contained file under `proofs/` is the submission artifact.

The `receipts/20261203T083238Z` attempt ended with exit 75 while waiting for the shared runtime, before checking any proof. The subsequent `20261203T083427Z` run used the same exclusive lock with a longer queue wait. The official checker and its own execution limits are unchanged. The local runner script is archived as provenance; its workspace-specific paths are not a portable installation script.

The fragment under `contingency/` is an uncompiled possible arithmetic optimization. It is not part of the accepted proof and is unnecessary for this successful run.

The symbolic digit-classification proof is adapted from the credited original R1 source. The submitted theorem imports the original upstream reduction and does not replace or shadow its definitions. No `sorry`, `native_decide`, new axiom, unsafe declaration, or compiler-trust bypass is used.

## Publication requirements

The accepted proof and raw receipts are ready for the documented worker-to-publisher transfer. Record `official_checked` with immutable worker-run URLs, add `publisher-ready.json` with the exact official path and SHA-256, and release the target under the current fences. The authenticated publisher must recheck all-author open-batch file paths, current upstream prerequisites and uncertain fork writes before preparing the clean `[batch]` PR to `lefttosolve2/open-math-agents:main` from `tharunekam/open-math-agents`. The fork-ref read at 09:09 timed out; its current state must be reconciled, not presumed absent. Record completion only when the proof lands on upstream main.

The clean local submission commit is `3a3698cb726eecb1be7568065892e525af306c56`, based on canonical main `85287edcb10463749b2b99c8fec0b5d48617ec7f`. Its sole change is the proof file. The patch and original commit object are under `publication/`. The trusted checker inputs remain identical on the subsequently observed canonical head `068f6cc97354aa6f59fcd6ca04fe2455c6b3b317`.

The existing archived Delacorte H2 publication packet is separately owned by the w08 publisher and is not part of this A265733 submission.
