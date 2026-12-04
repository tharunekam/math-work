# Review of the pinned logarithmic bridge

## Verdict and scope

**The final support implication passes source and receipt review.** This review covers `W22Bridge.log_bound_of_discrete` only. It does not certify a full child disproof, an official OMA checker result, or an eligible upstream submission. The stopped w22 target remains stopped.

The final source includes a module docstring and has SHA256 `81ea0e8ad5e931bd877a192f0b3595b7e0f29d99ebea0d094c575dfa5d69418f`. Its compile receipt records exit status 0 at `2026-12-04T06:45:28.073538+00:00`, empty stderr, and exactly this stdout:

```text
'W22Bridge.log_bound_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

I read the final source independently, compared its statement with the canonical reduction and pinned Formal Conjectures statement, checked that the receipt fingerprints this exact source, and verified that the local repository pins match the receipt. The coordinator ran the Lean command in session 19761; I did not repeat the compilation.

## Exact statement and mathematical checks

The hypothesis is exactly the discrete existence statement used by `OMA.R_Erdos32_erdos_32_variants_log_bound_R1.H2`, after unfolding that definition. It keeps the same set `A`, natural constants `C` and `N₀`, premise `1 ≤ C`, eventual prime coverage, and cardinality bound over `Finset.Icc 1 N`. The conclusion is the exact pinned expression `type_of% @Erdos32.erdos_32.variants.log_bound`.

The proof converts threshold coverage to an eventual statement, casts the finite cardinality estimate to the reals, and applies `Real.natLog_le_logb N 2`. Multiplication by the cast of `C` preserves the inequality because it is nonnegative. Unfolding `Real.logb` produces the big-O constant `(C : ℝ) / Real.log 2`. Norm removal uses natural cardinality nonnegativity and `Real.log_natCast_nonneg`; the Mathlib bounds cover `N = 0` and `N = 1` without adding a premise. The retained premise `1 ≤ C` is unnecessary to this direction.

The source contains no `sorry`, `admit`, custom `axiom`, or `native_decide`. It does not assume canonical H1 or use the upstream conjecture as a proof. The printed axiom set contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

Working directory: `/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/formal-conjectures`.

```sh
source /home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/env.sh
lake env lean /home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/w22-bridge/Bridge.lean
```

- Lean: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Source: `/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/w22-bridge/Bridge.lean`.
- Compile receipt: `/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/w22-bridge/Bridge.receipt.json`.

The earlier `REVIEW.json` and `REVIEW.md` are preserved as historical reviews. This separate record updates only the verification of the final pinned bridge. No full accepted-parent compilation, full child integration, official child checker run, claim, or submission was performed by this review.
