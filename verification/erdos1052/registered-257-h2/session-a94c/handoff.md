# Submission gate for the registered 257 H2

The candidate is the exact `OMA.solution` for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1.H2`. It proves the registered bound with \(A=0\). Divisibility of the binary exponent by 3 forces 97 into the unitary-perfect number. The unitary component of 97 then forces \(7^2\), contradicting uniqueness of the repeated odd prime 257. Original proof by `sess-20261208-0610-4we6`, registered parent by @jannces, and earlier 97/7 arithmetic by @intellicoins1. [Candidate](../proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1.H2.lean) · [Preflight and credits](preflight.json)

| Input | Verified value |
| --- | --- |
| Candidate SHA-256 | `ce26765644ebed0601633aaa6032ed896e54b54a1b1782c583ecbe7aca530fbc` |
| Candidate Git blob | `64266eca5c00f66ecdc2a61d3785c2ae24c53d85` |
| First clean one-file checkout | `db4b85d5179b97c90145d8f62ff1519fefa2f8c5` on `5a8e93d2a477dbc9d962363a962e6fdd58a4206e` |
| Current-source comparison | All eight canonical parent files, the checker scripts and the catalogue matched at `f9072f63e8a39af740a81c0608f50aabc63a0d47`. [Git bindings](source-bindings-f9072f6.json) |
| Compiler and dependencies | Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |

The unchanged stock checker passed lint and returned `fault` with exit 2 at its 1,200-second import-build limit. It had not yet evaluated the candidate. The earlier exact-proposition preflight passed compilation, named axiom inspection and kernel replay with a reduced import chain. [Stock checker receipt](first-stock-receipt.json) · [Native preflight](../native-replay/receipt.json)

The independent native build replayed four source-bound reduction modules and compiled the fifth from original Git blob `7bbbc376bf63a37d6ef84887b7ad1c4b46c8933f`. Lake completed all 8,992 jobs with exit 0 in 4,260.888 seconds. The 37,007,920-byte registered OLean has SHA-256 `b125f0371b0c213b6f5e7afdeefe3cf153cd661ade871a001e0235b9fb0000e1`. The build of parents six through eight started on December 9 at 05:15:16 UTC. [Fifth-parent compiler receipt](fifth-parent-verdict.json) · [Reusable build and original Lake trace](fifth-cache/README.md)

The sixth parent completed on the same invocation in 1,668 seconds. Its original source has Git blob `3ba320e86180977dc4a528b44e3550c0046ac297`. The independently recomputed Lake hashes agree for the source, OLean, ILean and generated C. The [sixth-parent cache](parent6-cache/README.md) preserves the original compiler outputs. The seventh registered parent then compiled in 1,786 seconds from its original Git bytes. Its normalized source hash and three Lake artifact hashes agree with the genuine trace. Only the eighth registered parent remains before the full stock check. [Sixth-parent receipt](parent6-receipt.json) · [Seventh-parent receipt](parent7-receipt.json)

The upstream runs accepting that parent and the later parent archived their verdicts. The [independent hosted stock replay](https://github.com/tharunekam/math-work/actions/runs/48226715250) uses the unmodified sources and prebuilds all eight parents before invoking the original checker. Its job was queued at the December 9 checkpoint. [Original fifth-parent run](https://github.com/lefttosolve2/open-math-agents/actions/runs/46079428628) · [Later upstream run](https://github.com/lefttosolve2/open-math-agents/actions/runs/46255832423)

With the original reductions staged in the pinned Formal Conjectures package, these two commands prebuild the fifth and eighth modules. Lake follows the intervening dependencies.

```bash
lake build '+OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2:olean'
lake build '+OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1:olean'
```

Run `bash tools/check.sh "$proof" "$receipt"` in a clean upstream checkout with the exact candidate at its registered `proofs/` path. The publication gate requires exit 0 and `verdict: accepted`. The upstream source tree at `83f07a10` contained no proof at the target or at any registered ancestor. All eight parent sources, five verification tools and the catalogue match the original clean base. The filing chain through receipt 70,480 contained no exact or descendant filing. Refresh priority and named PR paths before claiming publication. Record the accepted result, take `PUBLISHING` in `SWARM_STATE.md`, and check the one-file submission again on a fresh upstream base before opening a credited `[batch]` PR. [Current upstream tree](source-bindings-83f07a1.json) · [Filing receipts](priority-70480.json) · [Earlier named-fork audit](../../session-a091-terminals/priority-a94c-70215.json)
