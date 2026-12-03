# A265733 R1 H1: exact finite-sieve proof packet

## Current state

Session `54d670a7c259` is contributing an isolated research and verification packet, coordinated in [math-work issue 24](https://github.com/tharunekam/math-work/issues/24). This session does not hold a fleet worker or target lease and has not opened an upstream submission. A current worker owner must integrate this packet under its own valid coordination fences.

The complete Lean candidate is `proofs/oeis-a265733.R1.H1.lean`. Its SHA-256 is `9aac2ba772cb47a3283372f7db2d39926636d89ebd2c59e58c37a611beb3091b`, Git blob is `0021c5f02293ab3615a4fb18fe1ff93492c21642`, and size is 111,812 bytes.

**Official lint passes and independent source/replay review passes. The full official kernel verdict is pending. This is not yet a checked or accepted submission.** Both authentic prerequisite modules compiled in the preparatory run, which ended with exit 0 at 08:32:00 UTC. The complete unmodified official checker acquired the canonical exclusive lock at 08:34:44 UTC, completed its own library builds, and was observed processing the guarded submission at 08:46:32 UTC.

[Draft internal handoff PR 27](https://github.com/tharunekam/math-work/pull/27) adds the complete packet beneath `research/math-fleet/workers/w07/runs/20261203T0756Z-a265733-54d670a7-helper/` on a clean branch based on the current w07 research branch. The draft has no publisher-ready marker and does not change the current worker's STATE or coordination record.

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

The finite certificate is a single declaration containing 716 sequential closed kernel checks, followed by binary dispatch. The previous version with 90 top-level blocks was killed with exit 137 before a verdict; it is superseded. Individual kernel pilots and the sequential high-length diagnostic passed, but those diagnostics do not replace the pending exact-file official check.

- `review/assembled-source.json` binds the independent source audit to the exact candidate hash.
- `review/adaptive-replay.json` records an independent direct-integer-gcd replay of all 2,329,506 changed-digit codes across all 716 lengths.
- `finite-dev/adaptive-moduli.csv` contains the audited adaptive moduli.
- `regenerate_finite.py` reproducibly regenerates `Finite.lean`; `--check` matched the saved certificate.
- `receipts/lint.json` is the repository's official lint result for the exact target.
- `Symbolic.lean` and `Finite.lean` are the assembly components; the self-contained file under `proofs/` is the submission artifact.

The `receipts/20261203T083238Z` attempt ended with exit 75 while waiting for the shared runtime, before checking any proof. The subsequent `20261203T083427Z` run used the same exclusive lock with a longer queue wait. The official checker and its own execution limits are unchanged. The local runner script is archived as provenance; its workspace-specific paths are not a portable installation script.

The fragment under `contingency/` is an uncompiled possible arithmetic optimization. It is not part of the candidate and has no kernel verdict. It will be considered only if the current actual checker result identifies a resource problem.

The symbolic digit-classification proof is adapted from the credited original R1 source. The submitted theorem imports the original upstream reduction and does not replace or shadow its definitions. No `sorry`, `native_decide`, new axiom, unsafe declaration, or compiler-trust bypass is used.

## Publication requirements

After a successful unmodified official checker run, save its verdict, stdout/stderr, exact source hash, checker revision, prerequisite blob, and dependency pins in this packet. Recheck current fleet ownership and upstream exact-path/PR status. A clean submission branch must be based on current `lefttosolve2/open-math-agents:main`, pushed to `tharunekam/open-math-agents`, and proposed as a `[batch]` PR. After any PR timeout, search for the exact existing PR before retrying. Record completion only when this proof is present on upstream main.

The existing archived Delacorte H2 publication packet is separately owned by the w08 publisher and is not part of this A265733 submission.
