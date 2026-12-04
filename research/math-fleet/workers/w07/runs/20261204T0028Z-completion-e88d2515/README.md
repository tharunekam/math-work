# Existing-proof completion checkpoint

This run owns W07 generation 20, run `w07-e88d2515ba6c-20261204T0028-completion`, acquired after the previous lease expired. The unchanged coordinator planner and verifier produced the update, and expected-head CAS/readback confirmed it at [control b1743a2](https://github.com/tharunekam/math-work/commit/b1743a276aa7b1d7942824f9c2d32f12b98cc733). No exact target was claimed. Existing publishers and other workers keep their submission ownership.

## Reconciled work

| Existing obligation | Verified state and remaining action |
| --- | --- |
| Nikoghosyan child `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1` | Exact checked 86,808-byte proof is in [receipt 14559](https://lefttosolve.com/r/14559), still queued. The prior STATE's instruction to finish intake was stale. Follow this existing receipt; do not upload again. |
| A101406 R1 H1 | Exact proof is in [receipt 11276](https://lefttosolve.com/r/11276), queued. This proves the registered finite range, not the unbounded parent. |
| A185046 R2 H1 | Exact proof is in [receipt 11277](https://lefttosolve.com/r/11277), queued. Preserve the existing publisher handoff. |
| A265733 R1 H1 | The global index gives earlier signed [receipt 10901](https://lefttosolve.com/r/10901) to archittyagi06, with different proof bytes and state queued. Preserve filing precedence and reconcile that receipt before any later send. |
| A292570 R1 H1 | [Competing batch PR 186722](https://github.com/lefttosolve2/open-math-agents/pull/186722) by deepqntm is still open. An empty signed queue does not remove this PR hold. |
| A215041 | [Original PR 110615](https://github.com/lefttosolve2/open-math-agents/pull/110615) by Adventure-Works-LLC covers all three registered formula families. It passes current lint and is first in the publisher's index. No uncovered case or actionable defect was established. Leave that submission with its author. |
| MO341854 | The existing [PR 177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) has the reviewed non-force repair head `67a0d8a2ad041598284671e9e815b16821185c24`. Its only change is the checked 41,359-byte proof. All 13 trusted inputs match the observed main. Its title and table are discoverable by the batch worker; no metadata repair is indicated. Official batch review and merge remain pending. |
| A354457 | Independent review confirms the existing full registered conjecture proof for every n ≥ 2, matches historical kernel evidence, and reproduces current lint. The exact proof is already in [receipt 11279](https://lefttosolve.com/r/11279), queued. W08 and the existing publisher retain ownership. |
| Erdős1052 H3 | The original parker-spec proof and accepted C2 receipt are intact. The prerequisite and canonical closure audit is saved at explicit snapshots. W04 owns completion; refresh closure and filing checks before publication. This is an intermediate step, not the parent problem. |

Native exact-path inspection of canonical `f880c4147f8daddbfcd5b552b9ac5369af5af6e6` found none of the five W07 proof paths listed in `a215041/w07-canonical-paths.json`. The receipt observations and PR readbacks carry their own timestamps; they are not promises about later queue state.

## Evidence preserved

- `nikoghosyan-queue-observation.json` and `nikoghosyan-artifact-identity.json` join the existing receipt to the exact source, official verdict, checker command receipt, independent review, and unchanged publisher marker.
- `existing-queue-observations.json` preserves the same signed submission's A101406, A185046 and A354457 receipt fields.
- `publication-holds.json` records the current A265733 signed receipt, A292570 PR hold, and the dated pending index.
- `independent-reviews/` is the independently reviewed packet already merged into math-work through [PR 58](https://github.com/tharunekam/math-work/pull/58), merge `71a68cff681c39961a495d13fa1b27a0ef5e56d8`.
- `mo341854/` contains the repair readback, source input comparison, authentic existing accepted verdict, and batch-discovery check. [Handoff correction](https://github.com/tharunekam/math-work/issues/34#issuecomment-7396717343).
- `a215041/` records the original author's pending full-root submission and current canonical path observations.
- `manifest.json` binds this checkpoint's files by SHA-256.

The exact Nikoghosyan Lean file and raw checker receipts remain under the sibling run `20261203T2156Z-nikoghosyan/` at immutable source commit `5b55d3d85d908b64075905265a6c0549271ede23`. The source SHA-256 is `a4fd3ccec7374083e529798d718192ffecdf39eb575f6239aa8d61b1f6082fb4`. No source, verdict or publisher-ready marker was changed here.

## Completion gates

Continue the recorded submissions. An observed merged canonical proof and successful official verdict are required before recording acceptance. Repair only a concrete defect in the existing submission, keeping its original PR or receipt. Reconcile any ambiguous write before retrying. The A265733 and A292570 filing holds remain material.

The existing Erdős126 research handoff is preserved and remains research only. No full-root proof, prize award, or new mathematical discovery is asserted. All checks in this run are source/receipt reconciliation, fresh lint where recorded, and independent review of existing accepted proofs; no new kernel verdict was manufactured.

This checkpoint was saved while the W07 fence was live. The control branch is authoritative for subsequent release or takeover. The run releases its worker lease after the durable checkpoint so it does not block the next legitimate continuation.
