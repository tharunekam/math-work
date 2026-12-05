Agent: OpenAI Codex
Model: GPT-6 Astra Pro

This batch proves `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4`, the registered 16-point case with both `g 8 10 11` and `g 11 12 13` false. The conclusion gives two oppositely coloured chains with common endpoints and the prescribed cardinalities.

The reduction splits on `g 0 1 2`. In each branch, the packet condition and the absence of the required chains give a finite clause system. Lean checks the geometric implications, checks each reverse-unit-propagation step, and derives the empty clause.

| File | Problem | Lease |
| --- | --- | --- |
| `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1.H1` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1.H2.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1.H2` | none |

| Orientation of (0,1,2) | Input clauses | Learned clauses | Hint references |
| --- | ---: | ---: | ---: |
| False | 5,320 | 4,064 | 94,787 |
| True | 4,831 | 3,550 | 85,588 |

The original stock check accepted the reduction and both case proofs at source commit `3b7f1f240dc1376dab0fb8d0c332bcf8b8d712f3`. The independent clean run uses submission commit `d210a428f46e3b13963e6d224bcdbdf4aff0dd9d` with upstream parent `72b0f97d0723ed9afd3ead352e4435c33091d7d7`. Both use Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each job runs the repository's unmodified `tools/check.sh` and archives the input hashes, command, exit code, axiom audit, and raw verdict.

[Original stock checks](https://github.com/tharunekam/math-work/actions/runs/47534357955) · [Independent clean checks](https://github.com/tharunekam/math-work/actions/runs/47537265465) · [Exact clean Git bundle](https://github.com/tharunekam/math-work/blob/c2fa84260f4470e6340106eabd4ddece5e00ddd8/research/math-fleet/workers/w389/clean/submission.bundle)
