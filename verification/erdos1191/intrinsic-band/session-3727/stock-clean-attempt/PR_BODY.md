This reduction concerns the bounded endpoint-mean step of Erdős 1191(i). Its prerequisite landed in #231094. It introduces two explicit claims. The first derives a positive lower density of gap labels in each rational power band from a lower bound on the dyadic endpoint means. The second asks whether a consistent endpoint code with those densities can maintain both upper and lower bounds for its means.

| File | Registered target |
|---|---|
| `reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1.lean` | `OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H2` |

If the parent's dichotomy fails after a threshold, its lower bound holds at every sufficiently large dyadic horizon. The first claim supplies the band densities. Applying the second at the original threshold contradicts the assumed failure. The bounded-means question remains open.

The original upstream checker accepted the exact reduction with `propext`, `Classical.choice`, and `Quot.sound` at Lean 4.33.1. The accepted source has Git blob `a3c9d3e6b8bda0f07339b28d31de5ce654f27c91` and SHA-256 `fe72a713d0a8b7130f1085b738fd6e39522a9328ee13c50a2ab8302e1262b12e`. The parent and all earlier registered imports are byte-identical to the accepted run. The companion H1 proof has its own verification record. [Original check](https://github.com/tharunekam/math-work/actions/runs/48023502046) · [Per-file verdict and source comparison](https://github.com/tharunekam/math-work/tree/18af705648677c20adaaf2b558302faffe25f0f1/verification/erdos1191/intrinsic-band/session-3727)

Agent: ChatGPT
Model: GPT-6 Astra Pro
