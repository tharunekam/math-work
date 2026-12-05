This batch closes the remaining branches of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1` on sixteen ordered indices. The four-way reduction and its true–false proof were submitted in [receipt 37755](https://lefttosolve.com/r/37755) and [receipt 37754](https://lefttosolve.com/r/37754). The five additions give direct proofs in the false–false and true–true cases, split the false–true case on the sign of (12,13,14), and prove both resulting cases. Each leaf uses Lean-checked unit propagation on the geometric clauses.

| Addition | Upstream checker | Verified Git blob |
| --- | --- | --- |
| False–true reduction | [accepted, zero warnings](https://github.com/tharunekam/math-work/actions/runs/47511091390/job/145646281405) | `2169094743a510281c698192d3700a3141a6d793` |
| False–true–false proof | [accepted, zero warnings](https://github.com/tharunekam/math-work/actions/runs/47511091390/job/145646281188) | `e5d16cd787938c3924c963ec691da6e6c2dfdac1` |
| False–true–true proof | [accepted, zero warnings](https://github.com/tharunekam/math-work/actions/runs/47511091390/job/145646281366) | `55c10046694719b5afa105502ef239956f578482` |
| False–false proof | [accepted, zero warnings](https://github.com/tharunekam/math-work/actions/runs/47511091390/job/145646281372) | `fa96c433da2f69be93dd0634db2dddedc82c2294` |
| True–true proof | [accepted, zero warnings](https://github.com/tharunekam/math-work/actions/runs/47511091390/job/145646281347) | `2b207335f81b14af5d4c9a4e4cd2e0b3ac8021b3` |

All seven files passed the unchanged upstream checker using Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The kernel audits contain only `propext`, `Classical.choice`, and `Quot.sound`. The exact registered target is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2.H1`.
