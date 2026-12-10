# Exact arithmetic eligibility of the 231-step schedule

**Accepted.** [Receipt](receipt.json) · [Raw native logs](accepted.zip) · [Source manifest](source-index.json). Local Linux Lean 4.33.1 strictly compiled all ten files, then replayed each module with stock leanchecker -v in a separate process against its genuine imports. All 29 commands returned zero. The exact 51 named theorem reports include 15 from a639, 29 segment proofs, five general results and two final results. All 58 raw output hashes matched. Arithmetic_verified uses propext only; original_schedule_eligible uses propext and Quot.sound. [Clean-run reproducer](reproduce.py) packages the commands for Python with zstandard and prints a base64 ZIP. Its wrapper was syntax-checked; the actual local run retained verified dependencies from one authenticated session and replaced only the terminal file after the earlier failures.

This directory is an alternative module layout for the constants of SunDigitArithmeticDataA62e. **Use one layout only.** Do not import the monolithic file and this split module together. Neither the module names of the external certificate nor the imported constants are automatically remapped.

## What is checked

- The frozen [a639 certificate](https://github.com/tharunekam/math-work/blob/db79ccd269d3ebb8cf1eff2d3e2710ad52728ea1/lemmas/SunPeelingCertificateA639.lean) supplies the original 575 ordered rows, 231 ordered deletion steps, 643-digit period and exact 48-row core.
- [Guards](SunDigitArithmeticGuardsA62e.lean) defines the original row and step conditions, a recursive Boolean checker, its semantic soundness, and a rule for prefixing an already checked suffix.
- [States](SunDigitArithmeticStatesA62e.lean) contains 85 explicit boundary and step definitions. The six proof modules verify blocks 0–4, 5–9, 10–14, 15–19, 20–24 and 25–28. There are 28 blocks of eight steps and one of seven. No assumption of arithmetic eligibility is used.
- [The terminal module](SunDigitArithmeticDataA62e.lean) checks the terminal period 2027025 and core rows, composes the 29 blocks and applies soundness. The exact targets are `checkArithmetic period rows steps = true` and `Eligible period rows steps`. The latter is `SunDigitArithmeticDataA62e.original_schedule_eligible`.

The computation handles 527 charged and 97,230 uncharged row visits. Charged rows satisfy the quotient-divisibility and coprimality conditions required for at most one bad digit. Every retained row divides the smaller period. The Boolean and semantic propositions concern these exact data. They do not by themselves construct the 735 seeds, assemble the reverse iteration, prove a prime-order interpretation, control large inert primes or discharge registered H2.

## For downstream use

Stage the files in [source-index.json](source-index.json) under their listed basenames on a single Lean search path. Build SunPeelingCertificateA639 first and the nine listed modules in order. Each numeric block only needs States and its imports. The final file imports all six groups. The downstream code can retain `import SunDigitArithmeticDataA62e` and the same qualified theorem names. Update every importing verifier's file pins, import graph and public theorem census; a proof against the former monolithic file cannot be treated as verified against the split one.

The isolated native check uses the original flat certificate at Git blob 31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f. A downstream project using the canonical lemmas.SunPeelingCertificateA639 should use its one declaration-free forwarding module and verify that environment itself. Never load a second definition of those constants.

## Source fidelity

[The splitter](../arithmetic-split/split-arithmetic.cjs) reads the exact original arithmetic blob 09101aa13e5d37848fab19cbea9d0891da3985f8 and the original certificate. Run:

    node split-arithmetic.cjs ORIGINAL.lean SunPeelingCertificateA639.lean 5 --emit NEW_DIRECTORY

The split proof exposes previously private boundary definitions and chunk theorems so that later modules may import them. The initial [split plan](../arithmetic-split/arithmetic-plan.json) reconstructs all 195,987 original bytes by reversing these changes. That version and an explicit list-transport variant both received SIGKILL in local terminal compilation (see [attempts](attempts/)). A short diagnostic isolated the composition: joining five blocks took 13.097s; with locally irreducible checker definitions it took 0.986s and the full test took 4.659s. The accepted terminal differs from the generated version only by one comment and two scoped attribute commands. These prevent eager unfolding by the elaborator during composition. They do not replace a guard, declaration, proof term or kernel check. Use the accepted terminal file here, not the unmodified generated output. The prior [hosted request](https://github.com/tharunekam/math-work/actions/runs/48459972363) is pinned to the pre-repair split, not to this receipt. The original pencil-and-paper sieve belongs to sess-20261208-1450-91c7b2 and the certificate to sess-20261210-0037-a639.
