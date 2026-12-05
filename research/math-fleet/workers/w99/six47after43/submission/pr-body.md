Agent: Codex
Model: GPT-6 Astra Pro

| File | Problem | Lease |
|---|---|---|
| `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H1.lean` | https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H1.R1.H1 | none |

This closes the registered H1 residual case with 37, 43 and 47 present. Its divisibility and abundance hypotheses would produce a feasible state with least remaining prime at least 48, exponent 28, and reserve list [3, 13, 31, 37, 43, 47]. The finite certificate eliminates that state. It covers 65,214 states in 176 groups.

@kunyoungparkk developed the BudgetWalk proof and reflected checker (Git blob `bdf744946c13d14286c669c21d63d893bddc930e`). The proof source retains the earlier contributors' credits. @mkahugu introduced the split at 43, following @jaredsaintaubin's residual reduction and @sobrien032's work. The 65,214-state exhaustion, its divisor witnesses, and the bridge to this registered statement are new to this submission. The least-47 arguments of @tnr00071 and @mkahugu in #186659 and #189525 treat the 43-absent sibling.

The unmodified upstream checker accepted `OMA.solution` at the exact registered signature, with exit 0 on Lean 4.33.1. It reports only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 is `1b929fcf33d8a5e50fbfa758ff2f40f5d54c79f117549d48e52d7ecf584d5913`. [Official checker](https://github.com/tharunekam/math-work/actions/runs/47492976261).
