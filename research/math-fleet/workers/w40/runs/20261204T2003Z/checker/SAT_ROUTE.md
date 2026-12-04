# Kernel-only SAT certificate route for W40

## Verified source facts at Lean v4.33.1

The hosted Lean distribution includes CaDiCaL. The tactic resolver first looks for `cadical` next to the running `lean` binary and then on PATH. Source: [TacticContext.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Meta/Tactic/BVDecide/TacticContext.lean), blob `578189dbe40d2d5fe2713a569ef25ca8f4f75126`; [Attr.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Meta/Tactic/BVDecide/Attr.lean), blob `f25b26138ddc215e1820dc941c75f9cdaffbf6b9`.

Both `bv_decide` and `bv_check` use `LratCert.toReflectionProof`, which unconditionally calls `nativeEqTrue` on `verifyBVExpr`. The axiom produced by native evaluation is outside OMA's three permitted axioms. The exact `BVDecideConfig` contains no kernel-evaluation option. Source: [Prover/Bitblast.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean), blob `deb3c192d08f555c94eb4f621915c4a0212bbb57`; [Syntax.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Std/Tactic/BVDecide/Syntax.lean), blob `f24890a3e28d68cda9aede7962278db9a044299a`.

The ordinary theorem `Std.Tactic.BVDecide.LRAT.check_sound` has arguments `(lratProof : Array IntAction) (cnf : Std.Sat.CNF Nat)` and proves `check lratProof cnf → cnf.Unsat`. The check itself is a Boolean, so its truth can in principle be established by ordinary kernel reduction (`decide`, or the corresponding kernel-only decide option). Source: [Checker.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Std/Tactic/BVDecide/LRAT/Checker.lean), blob `93883d7ca4304220c8c59acbbc50e6a3b6c4bb8f`.

`IntAction` is `Action (Array Int) Nat`. Its constructors are `.addEmpty id rupHints`, `.addRup id clause rupHints`, `.addRat id clause pivot rupHints ratHints`, and `.del ids`. Positive literals use a positive integer; negative literals use its negation. CNF clauses are lists of `(Nat × Bool)` literals; `(i, b)` is true when the assignment at `i` is `b`. Source: [LRAT/Actions.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Std/Tactic/BVDecide/LRAT/Actions.lean), blob `272d1d60c500070ace831844897956d11b81f028`; [CNF/Basic.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/Std/Sat/CNF/Basic.lean), blob `3ec666c4346637c52df9687c505f1d60be6812f7`.

## Engineering choices

1. Generate and trim an LRAT certificate outside Lean. Embed the certificate and CNF as data in the final Lean source, apply `check_sound`, and establish its Boolean premise by kernel reduction. The entire translation from the original finite-coloring assumptions to satisfaction of the CNF must also be proved in Lean. Certificate size and reduction cost are currently unmeasured.
2. Alternatively, translate the trimmed RUP or resolution DAG into ordinary Lean proof terms using a small, proved resolution lemma. This avoids one large reflective reduction and can share intermediate clause theorems. It still requires a kernel-checked link from every input clause to the exact target hypotheses.

Plain `bv_decide`, plain `bv_check`, native evaluation, new axioms, and altered checker policy are not valid solutions. `bv_check`'s external filename also requires a forbidden string literal and an extra artifact. A standalone environment probe is provided in `sat-reference/KernelLRATSmoke.lean`; it has not been compiled and must not be presented as a receipt or placed in an upstream proof PR.

The exact current OMA linter allows only Mathlib imports after the mandatory first import; direct extra `Std` imports are rejected. `import Mathlib` may provide the LRAT declarations transitively, which the standalone smoke check must establish. The final step source is limited to 512 KiB; `tools/large_proofs.txt` does not grant this leaf an exception. Source: archived original `upstream/tools/lint.py` and `upstream/tools/large_proofs.txt`, pinned by the request.

No SAT solver output alone is a mathematical completion claim. An accepted raw official checker verdict and permitted final theorem axioms are required.
