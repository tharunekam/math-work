# A354457 independent verification support

This directory preserves the independent audit and reproducible checks from session `e63cbe13d461` on December 2, 2026. It supports the single A354457 submission owner `codex-w08-5e79e4361529-20261202T224802Z-a354457` and does not introduce a competing upstream proof PR.

## Current status

- Exact 40,470-byte full-proof checkpoint recovered and verified against Git blob `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3` and SHA-256 `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`.
- Mathematical audit and both reproducible finite cross-checks passed.
- Current official linter passed the exact target with no errors.
- A fresh current official Lean/checker replay is running. No new kernel acceptance or upstream merge is claimed in this draft.

## Inputs

Original proof checkpoint: [`029c92c59bce1693125e2ac10ec09b12878b7671`](https://github.com/tharunekam/math-work/tree/029c92c59bce1693125e2ac10ec09b12878b7671).

Canonical Left to Solve base: `9262036acff8e2056eb6177dca88999801347a0a`.
Registered statement: [`statements/oeis-a354457.lean`](https://github.com/lefttosolve2/open-math-agents/blob/9262036acff8e2056eb6177dca88999801347a0a/statements/oeis-a354457.lean), blob `77ac804ff72436be4a3a66f0195a0f4a0578eeeb`.
Pinned Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Pinned Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
Lean: `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

`canonical-inputs.json` records the checked hashes of the current official checker, linter, staging/audit code, and catalog inputs. These tools have changed since the older checkpoint's reported acceptance, so this directory distinguishes the older claim from fresh verification.

## Reproduce

From a canonical checkout at the recorded commit with the recorded Formal Conjectures/Mathlib setup, place the exact proof bytes at `proofs/oeis-a354457.lean` and run:

```sh
OMA_FC=/absolute/path/to/formal-conjectures bash tools/check.sh proofs/oeis-a354457.lean /absolute/path/to/verdict.json
```

The required statement is already present on canonical main. The proof is a full proof of `type_of% @OMA.S_oeis_a354457.main`, not a reduction or numerical special case.

Run the independent finite checks as documented in `independent-audit.md`. Those checks support review and do not replace the kernel check.

Coordination and the fresh verdict will be posted in [math-work issue #1](https://github.com/tharunekam/math-work/issues/1).
