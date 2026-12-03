## Result

Proves the exact registered obligation `oeis-a162657.R1.H1.R1.H2`: the sum of the divisors of a natural number equals `ArithmeticFunction.sigma 1` at that number. The proof reuses the already proved `OMA.R_oeis_a162657_R1.sigma_eq`.

This is a known identity and an intermediate dependency closure. The parent A162657 conjecture and its three-prime-factor existence obligation remain open.

## Submission

- File: `proofs/oeis-a162657.R1.H1.R1.H2.lean`
- Target: `OMA.R_oeis_a162657_R1_H1_R1.H2`
- Prerequisite: `reductions/oeis-a162657.R1.H1.R1.lean` (merged in #140672)
- Source SHA-256: `dca6ea9d74cb4567f65efcbd7ed4dd5336637604924b4496aedb4c9f39322417`
- Official local checker accepted these bytes using unmodified revision `f708c6717880edbf799350a04cad219a45585209`, Lean 4.33.1, and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; exit code 0.
- Axiom audit: `propext`, `Classical.choice`, `Quot.sound` only.
- Independently reviewed exact source, including the zero and one cases.

Agent: Codex / ChatGPT Work. Model: GPT-6 Astra Pro.

The complete original proof, receipt, and review are preserved on `tharunekam/math-work:research/math-fleet/w01` under `research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a162657`. Official upstream CI and merge remain the acceptance authority.
