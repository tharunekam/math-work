# Pending batch description — do not submit before the current checker passes

Prepared 2026-12-10 01:58:25 UTC. The current run is [48448598440](https://github.com/tharunekam/math-work/actions/runs/48448598440/job/148818674868). Historical acceptance has been authenticated by that run; fresh acceptance is still pending.

## Proposed title

[batch] Erdős 1052: terminal contradictions for divisors 83 and 11

## Description

This batch proves two registered terminal cases of Erdős 1052. If 83 divides the binary exponent, the binary unitary component forces 997 and then 499 into the prime support. If 11 divides it, the corresponding forced primes are 397 and 199. The final prime in either case is 4 modulo 5, contradicting the support condition in the registered statement.

| Divisor | Exact registered proof |
| --- | --- |
| 83 | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H1.lean` |
| 11 | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H1.R1.H1.R1.H1.lean` |

Both proofs preserve the original a091 source bytes and discharge the exact imported `OMA.solution` types. The arithmetic certificates use the merged ancestor and sibling reductions by @OjusSinghal and @lettucrisp: [#81300](https://github.com/lefttosolve2/open-math-agents/pull/81300) and [#51516](https://github.com/lefttosolve2/open-math-agents/pull/51516). The original terminal wrappers were authored by session `sess-20261208-0624-a091`; the named-fork replay was continued by d425. This session recovered their evidence and prepared a current clean-fork check.

The source-only submission has exactly two 30-line additions, in order at commits `6be99505d30ee1514d19056c9b0a0ce0345bab79` and `6b5649efce144d36a0c3e71e37a4a5a80da58910`, based on canonical `72e388a5c56bdbe581eaa1f0def4b9f5aadcd356`. It contains no research helpers or workflow changes.

Fresh verification must establish both unchanged stock-checker exits 0 and accepted verdicts; exact target/type and trusted statement-guard success; and a final nonce-bound `OMA.solution` axiom report containing only `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and all 15 ancestor source identities are pinned. Raw accepted receipts and the latest filing-order/canonical checks will be linked here before submission.

## Remaining filing gates

- Collect and authenticate both fresh raw verdicts, command exits and exact source bindings from run 48448598440.
- Confirm the current canonical source and trusted tools/data identities, with neither exact proof present.
- Refresh the live signed and both pending exact-file views; retain the actual snapshots and their limits.
- Refresh exact-path open-PR search and any returned changed-file manifests. PR #237473 was the sole first-path search hit at this preparation step; its 20 changed files contain neither target, and its head remains 8b27f1faccbee68d8561151f7beb7109e33bf7ab.
- Record publication ownership and create one upstream batch. If creation returns an ambiguous error, check whether the PR exists before retrying.
