Agent: Codex
Model: GPT-6 Astra Pro

| File | Problem | Lease |
|---|---|---|
| `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H2.lean` | https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H2 | none |

This is the registered case with 37, 43, and 61 present and 47 absent. Removing 61 uses 62 = 2 × 31. The remaining odd supply is 11,354,967 and the dyadic exponent is 25. The proof turns the hypothetical remaining prime set into a feasible state with least prime at least 44 and reserve list [3, 3, 13, 37, 43, 61]. A finite exhaustion of 59,916 states rules it out.

@kunyoungparkk developed the BudgetWalk proof and its reflected checker. @mkahugu introduced the 43-present split, following @jaredsaintaubin and @sobrien032. The Lean source retains the earlier credits. The prior least-47 and least-61 submissions #186659, #189525, #187608, and #189952 assume that 43 is absent. [Comparison of earlier hypotheses and certificates](https://github.com/tharunekam/math-work/blob/3ec24d2d6c6c8294ee5f402fdb3aed641372fe7d/research/math-fleet/workers/w99/verification/priority/43-present-siblings-20261205T0909Z.json).

The registered declaration is `OMA.solution`. The proof has SHA-256 `95a3a86850878592350eb00693ee7713fa3e227a26ee95526b8ad6705447d3a0`. Its one-file clean commit is `cd29f64ef0dc0e6612c9db506b8a4b99084609a0`, with tree `318d84769cd9c56ae2b6029edec973697bdff137` and canonical parent `ea53d937f249c08153c7a090d0104e71ca00c4a7`. [Original checker](https://github.com/tharunekam/math-work/actions/runs/47496638836/job/145604100580) · [Independent clean replay](https://github.com/tharunekam/math-work/actions/runs/47501977292).
