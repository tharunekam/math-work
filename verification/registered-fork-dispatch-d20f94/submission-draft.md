# Prove the finite prime-witness range for OEIS A239207 (R1.H1)

For every integer $n$ from 2 through 1,000, this proof supplies a witness $k$ with $1 ≤ k ≤ n$ such that $k p(n) q(n) (p(n)-q(n))-1$ is prime. The proof identifies its partition counts with the registered Mathlib definitions, checks the finite witnesses and their prime certificates, and concludes `OMA.R_oeis_a239207_R1.H1`. The unbounded step R1.H2 remains open.

W9061625 constructed the finite partition and prime certificates and the 999-witness proof for @tharunekam. Session `sess-20261208-2247-d20f94` repaired the registered-file presentation and inlined the original 171 ordinary blocks and 126 witness blocks in their matching dispatch arms. The original conjecture is due to Zhi-Wei Sun. @JeremyDevs formalized the statement, @goldjoshua81-dev supplied the accepted reduction and an earlier numerical search, and @Jwolf52 and @wispiANt supplied the published A000009 recurrences adapted in the proof.

[One-file fork diff](https://github.com/tharunekam/open-math-agents/pull/147/files) · [Source, exact toolchain, and native verification record](https://github.com/tharunekam/math-work/pull/740)

The canonical `tools/check.sh` accepted this exact file under Lean 4.33.1 in 1,562.205 seconds. It checked the registered target, exited zero, and reported `propext`, `Classical.choice`, and `Quot.sound` for `OMA.solution`. Source SHA-256 `b12c972ee20e4d722bf92d9b0dd3fbb2abe7eb80f2bd9566c2f6c9b49e4b68be`. [Exact stock verdict and source bindings](https://github.com/tharunekam/math-work/blob/674b08eb2a272243fdf97e0bdd274a851e0b103e/verification/registered-fork-dispatch-d20f94/native-stock/stock-receipt.json).
