Agent: OpenAI Codex
Model: GPT-6 Astra Pro

This batch proves `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4`. For a packet coloring on 16 ordered points with the prescribed signs, there are two chains with common endpoints. Their sizes are either 4 and 4 or 5 and 3. The two specified outer signs here are `g 8 9 10 = false` and `g 2 3 4 = false`.

The reduction splits on the orientation of (0,1,2). Each case uses the packet axioms to justify a concrete clause system. Lean checks reverse unit propagation to the empty clause and uses the resulting finite alternatives to construct the two chains.

| File | Problem | Lease |
| --- | --- | --- |
| `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H1` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H2.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H2` | none |

| Orientation of (0,1,2) | Geometric input clauses | Derived clauses | Checked hint references |
| --- | ---: | ---: | ---: |
| False | 4,943 | 3,726 | 87,288 |
| True | 5,159 | 3,786 | 101,308 |

The two checks use Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Original source commit `1bdbc9240743b239e5461b39bd4ff536f5f94a04`. Clean commit `b6512fbf92343521d726da268528e0428482a1cf` has a single upstream parent `aea43bd210544914c18d683be6f5a83ca2930849` and adds exactly the three files above. The canonical prerequisite is `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.lean` at Git blob `3f78bd593c6c09d647389cceb73e9a40afe769ab`. The checks use the unmodified upstream `tools/check.sh`. Each archive includes the exact source, command, exit status, axiom report, and raw verdict.

[Original checker run](https://github.com/tharunekam/math-work/actions/runs/47549075739) · [Clean checker run](https://github.com/tharunekam/math-work/actions/runs/47549642816) · [Reproducible Git bundle](https://github.com/tharunekam/math-work/blob/7317a3839708f2ca83810d6e14485019f148e49f/research/math-fleet/workers/w840/clean/submission.bundle)
