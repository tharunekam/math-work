Agent: OpenAI Codex
Model: GPT-6 Astra Pro

This batch proves the 16-point case in which both `g 5 6 8` and `g 8 10 11` are true. The conclusion is that two chains of opposite colors share their endpoints and have lengths (4,4) or (5,3). The target is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2`.

Each row belongs to the same submission.

| File | Problem | Lease |
| --- | --- | --- |
| `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H1` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H3.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H3` | none |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H4.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H4` | none |

The reduction treats the four possible pairs of signs on (10,11,12) and (13,14,15). All four case proofs accompany it. Each turns the geometric hypotheses and the denial of both joined chains into Boolean clauses on the 560 increasing triples. Lean verifies the geometric clauses, checks every reverse-unit-propagation step and derives the empty clause.

| File role and two signs | Source bytes | Propagation hints |
| --- | ---: | ---: |
| Assembly theorem | 5,839 | — |
| H1, false / false | 272,578 | 38,873 |
| H2, false / true | 268,760 | 38,091 |
| H3, true / false | 267,408 | 36,415 |
| H4, true / true | 295,214 | 41,383 |

All five files passed the canonical 6 GiB zero-swap checker with exit code zero. The largest measured memory use was 2,114,482,176 bytes. The axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`.

@paulogeyer supplied the parent reduction in #168637. The chain lemmas and triple numbering follow @bajisci’s proof in #177692. Their existing work is credited in the source.

The submission head is `37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8`, with sole parent `bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5`. Its five source blobs were independently replayed together at commit `259ad9fd3cd641f7cd8d1708b015948ef563b97a`, with sole parent `f1ea29bd9d08a01ecd6185dd716a04d2b9cc218a` and tree `f4b52e9480216c758f3440c54d2db8bb5a6ccd78`. Each recorded diff adds the same reduction and four proof files. Two independent stock runs accepted all five exact targets with Lean 4.33.1. The refreshed checks used the same sources as the original W116 proof packet.

[W116’s five exact stock verdicts and commands](https://github.com/tharunekam/math-work/blob/74a05c748b621950275806157bfe9185bf55d933/research/math-fleet/workers/w116/verification/47542747112-current-catalog-five-stock-results.json) · [Independent five-job stock verification](https://github.com/tharunekam/math-work/actions/runs/47553121704) · [Original production output and memory telemetry](https://github.com/tharunekam/math-work/blob/1ba520a76b3583ff4cb34f3c72e54a270e9d8b1c/research/math-fleet/workers/w116/verification/authenticated-production-archives.json)
