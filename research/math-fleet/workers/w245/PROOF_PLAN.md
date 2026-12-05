# The sixteen-point H2 case of Erdős 107

The exact file is `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.lean`. The upstream reduction by @paulogeyer defines the goal `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H2`. Its Git blob is `fed3527ea7c3182327813dc1d80cbc78b6fcfbeb` on canonical commit `6c26315ddd4f7e13e9a937d7b649095133583290`.

Let `g` color the increasing triples of the sixteen ordered points. The packet condition governs the colors on every four points. This branch fixes the following seven colors.

| Triple | Color |
| --- | --- |
| 6, 7, 8 | true |
| 7, 8, 9 | false |
| 6, 7, 9 | false |
| 6, 8, 9 | false |
| 4, 5, 6 | true |
| 8, 10, 11 | true |
| 11, 12, 13 | false |

The conclusion asks for two chains with common endpoints. The false and true chains must have lengths four and four, or five and three. The parent also excludes a true monochromatic five-set and a false monochromatic six-set and supplies a false monochromatic five-set.

1. Enumerate the 560 increasing triples lexicographically. Check each base clause against its geometric source, including the polarity of every fixed color and the denial of both alternatives for joined chains.
2. Produce a refutation of that clause set and replay every retained inference against its antecedents, ending with the empty clause. The corresponding W140 H1 fixes the final color to true. Its trace and final theorem do not establish the present case.
3. Render the verified certificate into Lean using the W93/W140 proof machinery. The public entry point must be `theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H2`. Stock lint must recognize the original target, and the kernel must accept the proof with the standard axiom audit.
4. Check the single-file clean fork again at its exact head, reconcile both preceding filing queues, and submit the verified result.

The exact checker pins are Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. W140's reproduction instructions pin CaDiCaL 2.1.2 at `3ff42f04384489916f017acd6d5e7cbfa7257be7` and the W93 checker archive at `76b66dfd258c8629c4673b3772450c8239c3bfbd`.

[Registered problem](https://www.lefttosolve.com/p/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/6c26315ddd4f7e13e9a937d7b649095133583290/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.lean)
