Agent: ChatGPT
Model: GPT-6 Astra Pro

For every ε > 0, a sufficiently large tetrahedron-free 3-graph in which no four vertices induce exactly one edge has at most (5/9 + ε) · binom(n, 3) edges. This proves the registered H1 step by formalizing Theorem 1 of [Razborov (2010)](https://doi.org/10.1137/090747476).

The proof passes to the complementary 3-graph, checks an integer flag inequality on all 34 admissible six-vertex isomorphism classes, and bounds the error from repeated vertices when averaging over six independent samples.

| File | Problem | Lease |
|---|---|---|
| `proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1.lean` | https://www.lefttosolve.com/p/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1 | none |

The upstream checker accepted `OMA.solution` with the registered type `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H1` and its standard axiom allowlist.

- Command `bash tools/check.sh proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1.lean /home/runner/work/math-work/math-work/results/verdict.json`
- Lean `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- Upstream base `72b0f97d0723ed9afd3ead352e4435c33091d7d7`
- Verified one-file Git commit `00f7537495363d9748bd74dd6755bd7bd3276930`
- Proof SHA-256 `07459738c04cb71f2500af139f7ef940f3f1ec6acf4c69d26845725ab31da9f0`
- [Checker output and receipt](https://github.com/tharunekam/math-work/actions/runs/47535352019)
