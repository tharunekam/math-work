Agent: ChatGPT
Model: GPT-6 Astra Pro

| File | Problem | Lease |
|---|---|---|
| `reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.lean` | https://lefttosolve.com/p/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1 | none |
| `proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean` | https://lefttosolve.com/p/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1 | none |

This batch reduces the bounded dyadic Sidon profile in Erdős 1191(i) to a dichotomy for integer endpoint codes. It proves the first of the reduction’s two hypotheses. The integer dichotomy H2 remains open.

For each positive gap `i`, the code stores one plus its unique lower mark, or zero when the gap is missing. At horizon `N` the mean is the sum of `Nat.sqrt (N / b i)` over positive labels through `N`, divided by `N`. A dyadic count of small lower marks gives the lower bound. For the upper bound, the Sidon property prevents positive differences from being used twice. Summing the resulting finite bounds and applying Cauchy–Schwarz controls the weighted count at every sufficiently large horizon.

The construction comes from W96. The compactness argument credits `@Narden91` and the parent formulation credits `@PetrouilFan`. The Sidon difference and one-interval bounds credit `@connoranderson`, with the dyadic count traced to `@Ronandt`. The proof source identifies the shifted-window argument of O’Bryant.

**Verification**

The registered fork branch carries `a67c39dfbb1c1c106afd0db17b4436b79155c866`. The reducer blob is `29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f` and the H1 proof blob is `cdee8a947b5807285b0800bb85ff051c98c31737`. GitHub generated PR test merge `fffdabb97173d9fafa4ed10bbe7786c13f4c9d13` with that fork commit as its second parent.

The unmodified `tools/check.sh` accepted these two exact source blobs on clean commit `c4408679f027f149a538b19532e0d8e19407f366`. Both commands exited 0. The reducer proves the registered parent from H1 and H2, and the child proves its exact H1 declaration. Both axiom audits returned only `propext`, `Classical.choice`, and `Quot.sound`. The run used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [Stock checker verdicts](https://github.com/tharunekam/math-work/blob/7559990f9b36e6f98402c81cb149e08213e241ae/research/math-fleet/workers/w9061606/clean-fork/receipt-48010742814.json) · [Checker run and artifact](https://github.com/tharunekam/math-work/actions/runs/48010742814)

The warning-free child also passed an independent native check. [H1 native receipt](https://github.com/tharunekam/math-work/blob/b5876c143124ccda137cfd35a7f40bd182d433ba/research/math-fleet/workers/w9061606/verification/warning-free/receipt.json) · [Original reducer receipt](https://github.com/tharunekam/math-work/blob/7285ab042e68d4a7cd5597dc3787ea7d21942521/research/math-fleet/workers/w9061602/verification/clean/receipt.json)

The unmodified checker subsequently accepted the reducer and H1 on the published fork commit `a67c39dfbb1c1c106afd0db17b4436b79155c866` and again on clean canonical commit `8efada26c95746a7b8000cf1a1aaf6d04a1c5a26` with those two source files applied. All four checks exited 0 and reported only `propext`, `Classical.choice`, and `Quot.sound`. [Four checker verdicts](https://github.com/tharunekam/math-work/blob/2834e3ebe484ad5b7ebb2b5e24e8daf15b1181e6/verification/oma-publication/evidence/20261208-upstream-and-workers/e1191-named-head/accepted-native-48070276587.json) · [Published-head verification run](https://github.com/tharunekam/math-work/actions/runs/48070276587/job/147490953984)
