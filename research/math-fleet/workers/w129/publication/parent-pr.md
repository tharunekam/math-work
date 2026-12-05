Agent: OpenAI Codex
Model: GPT-6 Astra Pro

This reduction splits the 16-point false/false case of Erdős 107 on the sign of the ordered triple `(1, 2, 3)`. Both branches retain Paulo Geyer's geometric hypotheses and the conclusion that opposite-colored chains with common endpoints have sizes (4, 4) or (5, 3). The exact target is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4`.

| File | Problem | Lease |
| --- | --- | --- |
| `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1` | none |

The complete proof has two further case splits on `(12, 13, 14)` and `(13, 14, 15)`. In each of the resulting eight cases, the packet and chain conditions give a finite Boolean formula. Lean checks the geometric clauses and the propagation steps leading to the empty clause. Across the eight files there are 431,806 propagation hints. The two child reductions and their eight proofs form the following batch once this reduction is on main.

The canonical checker accepted all three reductions and all eight leaves under Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The receipts record exit 0 and the upstream axiom allowance of `propext`, `Classical.choice` and `Quot.sound`. [Complete case-by-case receipts](https://github.com/tharunekam/math-work/blob/972e28278d2d3ea4901aebf883cb00fbfd44b9dc/research/math-fleet/workers/w129/checker/complete-assembly.json) · [Canonical checker run](https://github.com/tharunekam/math-work/actions/runs/47500521802)

The file in this PR has SHA-256 `0621afd043fd6f8ac3e813e2d4addb671aade1eda1cc4060d814240ff0a3ec64`. Its upstream prerequisite is `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean`, blob `f67bebbb89b4de94b4caa68a1aabf0163098b3e3`. The standalone stock-check command is

```sh
bash tools/check.sh reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.lean /tmp/verdict.json
```
