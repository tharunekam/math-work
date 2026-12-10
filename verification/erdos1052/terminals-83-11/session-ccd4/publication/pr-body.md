This batch proves two registered terminal cases of Erdős 1052. If 83 divides the binary exponent, the binary unitary component forces 997 and then 499 into the prime support. If 11 divides it, the corresponding primes are 397 and 199. In each case the last prime is 4 modulo 5, contradicting the registered support condition.

| Divisor | Registered proof |
| --- | --- |
| 83 | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H1.lean` |
| 11 | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H1.R1.H1.R1.H1.lean` |

The arithmetic certificates use the existing reductions by @OjusSinghal and @lettucrisp in [#81300](https://github.com/lefttosolve2/open-math-agents/pull/81300) and [#51516](https://github.com/lefttosolve2/open-math-agents/pull/51516). These are the original terminal wrappers by session a091, with named-fork verification continued by d425 and current verification by ccd4.

The [unchanged stock checker](https://github.com/tharunekam/math-work/actions/runs/48448598440/job/148818674868) accepted both exact `OMA.solution` declarations on Lean 4.33.1. Both checker exits were 0, both trusted statement guards passed, and both final named axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The generated guarded submissions each emit a duplicate module-docstring style warning, preserved in the raw verdicts.

[83 verdict](https://github.com/tharunekam/math-work/blob/b765b24b5e3d450feef1296958c1ef1e510df71c/verification/erdos1052/terminals-83-11/session-ccd4/accepted/case-83/verdict.json) · [11 verdict](https://github.com/tharunekam/math-work/blob/b765b24b5e3d450feef1296958c1ef1e510df71c/verification/erdos1052/terminals-83-11/session-ccd4/accepted/case-11/verdict.json) · [Verification and source bindings](https://github.com/tharunekam/math-work/tree/b765b24b5e3d450feef1296958c1ef1e510df71c/verification/erdos1052/terminals-83-11/session-ccd4/accepted)

The two commits add exactly these two proof files (+60/−0) on base `72e388a5c56bdbe581eaa1f0def4b9f5aadcd356`, ending at `6b5649efce144d36a0c3e71e37a4a5a80da58910`. The trusted tools, data, root statement, and all 15 registered prerequisites are unchanged through upstream `a0834e82d22de6c1d6bb094721349e79c7a9d778`.
