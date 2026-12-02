# Bounded Linnik dependency audit

Delegated primary-source and local-source review on 2 December 2026 found no verified replacement for the uniform least-prime bound currently proved by the private MissingLinnik dependency.

The pinned Mathlib source at `0df444a360eaa60ab8c11dca51a86af692955474` contains no `linnik` or `leastPrimeMod` source occurrence. `Nat.forall_exists_prime_gt_and_modEq` in `Mathlib/NumberTheory/LSeries/PrimesInAP.lean` supplies arbitrarily large primes in a reduced residue class, but no uniform upper bound. The A302920 proof needs absolute positive constants C,L with a prime p <= C*q^L in every reduced residue class.

An unresolved lead is the old `leanprover-community/riemann-hypothesis` revision `e50d09817ad81469f737e8f637561e6ccf86c670`. Issue39 identifies the proposition `GlobalTheory.Published.Linnik` and a purported proof constant `UpperTheory.Lit.linnik`. The exact defining source was inaccessible in the bounded web review. An accessible wrapper imports and uses that constant, which does not establish the constant's transitive axioms. No source was copied or compiled.

The current rewritten RH repository's advertised Apache-2.0 license does not establish the applicable license for the older source identified by that issue. Its README states that the original source was unlicensed and describes the subsequent rewrite. The reviewed current index did not expose a replacement Linnik theorem.

Another hit, `Shashi456/erdos-formalizations` P694, explicitly declares its `linnik_dvd` as an axiom and addresses only a restricted residue class. It cannot replace the required unconditional theorem.

Retain the existing verified MissingLinnik route pending the requested permission. This was a bounded search, not a proof that no other formalization exists. Do not substitute an unproved literature assumption or infer redistribution permission from a different revision's license.

## Primary leads inspected by the reviewer

- https://github.com/leanprover-community/riemann-hypothesis/issues/39
- https://github.com/leanprover-community/riemann-hypothesis/blob/e50d09817ad81469f737e8f637561e6ccf86c670/src/Development/AutomorphicArithmetic/ThetaCorrespondence/Linnik.lean
- https://github.com/leanprover-community/riemann-hypothesis/blob/main/NOTICE
- https://github.com/leanprover-community/riemann-hypothesis/blob/main/INDEX.md
- https://github.com/Shashi456/erdos-formalizations/blob/main/Erdos/P694/Proof.lean

No GitHub API writes, compilation, runtime mutation, publication or new problem claim occurred during this audit.
