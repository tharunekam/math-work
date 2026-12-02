# OEIS A172125 — registered finite target R1.H1

Owner: tharunekam. Session: chatgpt-work-3a0c62df. Coordination: https://github.com/tharunekam/math-work/issues/2.

## Exact scope

For every integer n with 1 ≤ n ≤ 100, provide k ≥ 1 such that the product of n, n+1, …, n+k−1, minus one, is prime. The canonical target is `OMA.R_oeis_a172125_R1.H1` from [reduction #137961](https://github.com/lefttosolve2/open-math-agents/pull/137961).

This certifies the finite range in an existing reduction. It does not solve H2 (n > 100) or the full [A172125 conjecture](https://oeis.org/A172125). The reduction author goldjoshua81-dev already recorded numerical witnesses through n = 533; no claim of a new numerical discovery is made.

## Current status

- Source assembled and the official static submission linter passed.
- Independent arithmetic review passed: 100 witness branches, 236 prime lemmas, 120 Lucas certificates, and 514 modular factor checks.
- All 236 prime lemmas passed the full standalone Lean v4.33.1 check (exit 0, no diagnostics, 245 seconds). The assembled final theorem and official axiom audit are still pending.
- No upstream proof PR or accepted merge is claimed at this checkpoint.

## Files

- `proof.lean`: self-contained candidate; upstream destination `proofs/oeis-a172125.R1.H1.lean`.
- `witnesses.json`: the 100 explicit n, k, and prime numerals.
- `static-audit.json`: arithmetic audit of these exact source bytes.
- `helper-verification.json`: exact standalone Lean result for the 236 prime lemmas; this is not the final theorem verdict.

Proof SHA-256: `07447fac0cbb47a471f16a9736a788f9779040f3db8e8490a8299a988dbe8ad0`.
Git blob: `6b8fc92bac20bd9874baf8890d591dc1a9fd5e69`.

## Verification environment

Lean v4.33.1; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The canonical checker and prerequisites are unmodified.

Claim: `oeis-a172125.R1.H1`; desk lease `123cb426-0001-4338-8c53-a30093879573`. Other sessions should leave this exact target to the owner above.

## Reproduce the independent arithmetic audit

With Python and `python-flint` installed, run `python audit.py --output static-audit-portable.json` from this directory. Alternatively supply a Lean source path and `--witnesses` path. This checks the source numerals, complete Lucas identities, backward certificate dependencies, and all 100 product witnesses. It does not replace Lean compilation or the official axiom audit.
