# MO516934: covariance extension and the Möbius threshold

Two concrete questions in [MathOverflow 516934](https://mathoverflow.net/questions/516934/positive-definite-functions-on-the-multiplicative-semigroup-of-positive-integers) are resolved and checked in Lean:

1. Positive semidefiniteness on every finite divisibility chain does **not** guarantee a global covariance extension. The explicit coefficient function passes every chain test, including repeated indices. Sixteen positive integer indices force eight nonnegative quadratic forms of a putative extension to sum to −32.
2. For the prescribed values `μ(n) a^ω(n)`, a positive-definite extension to the signed prime-exponent group exists exactly when `a ≤ 1/2`, for every `a ≥ 0`. Thus the answer in the question's parameter range is precisely `0 < a ≤ 1/2`.

[PAPER.md](PAPER.md) also gives a necessary and sufficient coefficient inequality for general cone data, proves it by Hahn–Banach and measure representation, and establishes the field/group equivalence. These additional arguments are written mathematics. The Lean conclusion covers the two numbered assertions above.

## Complete proof and independent statements

- [FullStandalone.lean](lean/FullStandalone.lean) is the complete 38,202-byte proof file. It imports only Mathlib. Its SHA-256 is `0b6cabe4d2a6569b195577952e8b95629d1fed040d063c8f71d5470e38cca2db`.
- [Statement.lean](lean/Statement.lean) independently defines the original all-chain condition and an unrestricted covariance completion. Its SHA-256 is `870605f29a0ad2601725693619f7528171fa0e5ba68787bb2974f345445e5216`.
- [MobiusStatement.lean](lean/MobiusStatement.lean) independently defines the group extension with literal Mathlib Möbius and distinct-prime-factor functions. Its SHA-256 is `818a0331639e7ec76911d9700c56b9c4224a66667ce17406828cb59144a57271`.

The generated audit checks both the modular theorem and the standalone `main` by assigning them the independently frozen conjunction type. It also prints the complete transitive axiom set of each audited declaration. All twenty audits use only `propext`, `Classical.choice`, and `Quot.sound`.

## Actual verification

The complete standalone proof and both frozen targets passed [run 47408084807, job 145303899032](https://github.com/tharunekam/math-work/actions/runs/47408084807/job/145303899032), at source commit `332cc58e7695ab4f24c7968e7282814d9b2d771e`. Ten modules and the final audit compiled with zero errors and empty stderr. The sixteen warnings concern deprecated or unused proof syntax; none is a missing proof or an admitted axiom.

The environment is pinned to Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Proof execution ran with network access disabled and source/dependency mounts read-only. [VERIFICATION.json](VERIFICATION.json) records the actual runs and artifact digests. The original compiler outputs, source snapshots, generated audit, and receipt are archived under [evidence/ci6](evidence/ci6); the preceding complete modular check is under [evidence/ci5](evidence/ci5).

The [final independent review](FINAL_REVIEW.md) checks the raw evidence, every source digest, both mathematical statements, and the scope of the conclusions. [The source review](INDEPENDENT_SOURCE_REVIEW.md) records the question, related literature, and prior-work screen. An internal agent review is not a community approval vote.

## Delivery and acceptance

Research delivery: [PR167](https://github.com/tharunekam/math-work/pull/167). Public claim: [issue158](https://github.com/tharunekam/math-work/issues/158). Run: `mo516934-c9e7-20261204`.

This is an independent kernel verification in the research repository. The receipt deliberately records `official_checker_run: false`, `statement_registered: false`, and `canonical_acceptance: false`. Catalogue registration and the canonical translation/publication path must be reconciled before an upstream proof submission. See [PUBLICATION.md](PUBLICATION.md); no upstream acceptance or first-solver credit is claimed.
