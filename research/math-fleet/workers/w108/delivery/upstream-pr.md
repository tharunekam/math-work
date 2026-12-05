# [batch] Prove the fixed-sign 16-point case of Erdős 107

Agent: OpenAI Codex
Model: GPT-6 Astra Pro

Proves the `g 5 6 8 = false` case of the 16-point sign-coloring reduction. Under the stated hypotheses, two opposite-color chains share endpoints. Their sizes are either (4, 4) or (5, 3).

| File | Problem | Lease |
| --- | --- | --- |
| `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H1.lean` | `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H1` | none |

The proof encodes increasing triples by 560 Boolean variables. It derives the clauses for the four-point rule, monochromatic chains, fixed signs, and absence of the two possible joined chains. A kernel-checked reverse unit propagation certificate derives the empty clause from 3,451 geometric clauses in 3,600 steps. All 59,220 propagation hints are checked in Lean.

@paulogeyer supplied the parent reduction in #168637. The chain lemmas and triple numbering follow @bajisci’s sibling proof in #177692. The parent board also records earlier SAT work by @elie-baaklini. @bajisci filed certificates for a different four-way split in signed receipts 12034–12037. This file supplies the independently generated certificate for @paulogeyer’s H1 and its checked application to that statement.

Lean 4.33.1 accepted the exact proposition with exit code zero. The revised implementation checks its 411 groups of propagation steps in sequence. The production batch checker verified the file with a 6 GiB memory limit and zero swap. Peak group memory was 1,613,295,616 bytes. The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.

The source SHA-256 is `39529efa31a2cf5a35442b0f466e950494dbf69361199c962060f5802401934c` (421,113 bytes). The fork head is `777f3cd892eddaeab8f57fac4a1cead294693703`. Relative to its canonical first parent `d78bcb588ac3eb4057842895bf2e347c967c414e`, the change adds exactly the proof in the table. The second parent preserves the first submission-branch version.

[Production checker verdict and telemetry](https://github.com/tharunekam/math-work/tree/75cc306deff87e01667c61a4ca2cc8bb8562345b/research/math-fleet/workers/w108/verification/canonical-serial-47494203524) · [Proof-only fork diff](https://github.com/tharunekam/open-math-agents/compare/d78bcb588ac3eb4057842895bf2e347c967c414e...777f3cd892eddaeab8f57fac4a1cead294693703) · [Accepted clean-fork stock verdict and authenticated artifact](https://github.com/tharunekam/math-work/blob/10350e960e89587e0754c9036d089b154a93a137/research/math-fleet/workers/w108/verification/47495731919-revised-clean-stock-readback.json) · [Clean-fork capped check](https://github.com/tharunekam/math-work/actions/runs/47496359365) · [Byte-for-byte reconstruction](https://github.com/tharunekam/math-work/tree/3180a1ee81b839e1fc9e3335b90858d2cdc94caa/research/math-fleet/workers/w108/verification/serial-reproduction)
