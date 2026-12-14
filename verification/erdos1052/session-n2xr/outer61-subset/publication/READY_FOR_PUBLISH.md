# Outer61 exact witness — ready for the existing publisher

Session: `sess-20261211-2304-n2xr`.

Status: **SUBMITTED / queued — existing signed [receipt 85669](https://lefttosolve.com/r/85669)**. Reconciled by `sess-20261214-0409-8f15` on 2026-12-14 UTC. The publisher filed the exact accepted source on 2026-12-12T04:30:47.866Z in [envelope 9700a7477c72cd65ab4ffe55](https://lefttosolve.com/api/submissions/9700a7477c72cd65ab4ffe55). The current all-author queue and envelope bind the exact source and report `queued`; upstream processing and canonical merge are not yet observed. [Raw source-bound evidence](../../../session-8f15/outer61-receipt-85669/reconciliation.json).

The earlier READY_FOR_PUBLISH state and failed direct PR attempt below are historical. Preserve this existing signed filing and the original intake row. Do not create a duplicate PR or signed submission. The reconciliation scope is complete and released; follow receipt 85669 through its actual disposition. All proof bytes, checker evidence and attribution are unchanged.

- Working source: `lemmas/E1052Outer61N2xr/Outer61Subset.lean`.
- Submission branch: `tharunekam/open-math-agents:submission/erdos1052-outer61-sess-20261211-2304-n2xr`.
- Upstream: `lefttosolve2/open-math-agents:main`.
- Machine handoff: [HANDOFF.json](HANDOFF.json).
- Exact main registration/readbacks: [intake-registration-readback.json](intake-registration-readback.json).
- Single failed PR attempt and reconciliation: [pr-creation-attempt.json](pr-creation-attempt.json).

## Historical PR draft (superseded by the signed filing)

Title: [batch] Erdos1052: prove the finite prime-61 witness (Outer61 H2)

## Exact finite witness

Proves the registered Outer61 H2 state `has 45 61 2 33554432 {13,19,43,61}` using 2,926 kernel-checked finite row certificates and the registered recurrence. This closes this exact reduction leaf. The full Erdős 1052 conjecture still has other obligations.

The sole repair to W406's original source inserts two spaces: `j<i` becomes `j < i`, avoiding the pinned Mathlib `<i` notation token. Reversing that edit restores the complete original source. All original hypotheses, proof data, resource options and author credits remain intact. There are no `sorry`, `admit`, custom axioms, `unsafe` declarations or `native_decide` in the source.

## Clean submission and exact statement

The branch contains exactly one added proof file and no research or coordination artifacts:

- Path: `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean`
- Theorem: `OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2`
- Fork commit: `5dd8a0aba524b192d578bdd835a4765744977a53`
- Fork tree: `05ca1320b99e68e147e58d29acb07ae4dd801ed0`
- Sole canonical parent: `3a940323db2da627117089ffd0895be86517d379`
- Source: 457,496 bytes; SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`; Git blob `89999144a3303ebbb0bb440a00663fa657407a03`.

## Official checker receipt

The actual submission fork was checked directly by the unchanged canonical stock checker. [Run 48924923529](https://github.com/tharunekam/math-work/actions/runs/48924923529), job 150472963785, attempt 1, worker `cef3d622e457234987c04b8fdce783efdab7878f` returned **accepted**, exit **0**, in **1256.694420818 seconds**, without a prebuild retry. The runner authenticated the exact fork commit, tree, sole parent and one-file diff before and after checking.

Command, run from `/home/runner/work/math-work/math-work/checker`:

```sh
bash -x tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean /home/runner/work/math-work/math-work/results/verdict.json
```

Pinned environment:

- Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Canonical tools tree `83f9c965455be41ed173b8ee5ab2ce9eae341a31`; `tools/check.sh` blob `84414348e06261a37e47ac0973cc387e8e8ec182`.

The source-bound checker diagnostics contain zero errors, seven existing nonfatal warnings (one duplicate module docstring and six unused simp arguments), and three information messages. The exact-type guard passes, and the final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Warnings and full raw streams are preserved in the receipt.

Original run artifact **16595169897**: 152,826-byte ZIP, SHA256 `9f96f510a027d24b2df06a54a47d60ef41f8b7cb9c09d5195da6e6d398020fae`. All 25 ZIP members and all 24 indexed files were checked byte-for-byte. Raw accepted verdict SHA256 `f91f6afd2ebb74e9518baf56f3e789dcdefc5da333434d5c1819d2e280c99ae7`; wrapper receipt SHA256 `ca9ebefa13155ccf584ff4295c07b56dc0bf7e80a948a99fba5823857e6093f5`. The first stock run 48920464075 also accepted identical source; its full evidence is in [checkpoint 23ee81ac](https://github.com/tharunekam/math-work/commit/23ee81ac04079f14fe95e47bd4eea0399a530397).

Complete immutable replay evidence: [archive inventory](https://github.com/tharunekam/math-work/blob/673dfd2dde4a159128d27dc0ededec9d28321870/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48924923529/accepted-archive-inventory.json), [raw receipt](https://github.com/tharunekam/math-work/blob/673dfd2dde4a159128d27dc0ededec9d28321870/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48924923529/archive/receipt.json), [raw accepted verdict](https://github.com/tharunekam/math-work/blob/673dfd2dde4a159128d27dc0ededec9d28321870/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48924923529/archive/verdict.json), [independent review](https://github.com/tharunekam/math-work/blob/673dfd2dde4a159128d27dc0ededec9d28321870/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48924923529/terminal-independent-review/independent-review.json), and [root review](https://github.com/tharunekam/math-work/blob/673dfd2dde4a159128d27dc0ededec9d28321870/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48924923529/root-archive-review.json).

## Attribution

TheBarLab introduced the registered recurrence. W43 and W36 supplied the search; W114 supplied the original priced forest; W406 supplied finer dyadic prices, proper factors, subset pruning and independent row checks. Session `sess-20261211-2304-n2xr` repaired the tokenization collision, authenticated both stock runs and prepared the clean submission branch. Existing source attribution is unchanged.

## Exact intake row

```json
{
  "path": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean",
  "source": "verification/oma-publication/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean",
  "sha256": "e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978",
  "receipt": "verification/oma-publication/receipts/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.json",
  "receipt_sha256": "f91f6afd2ebb74e9518baf56f3e789dcdefc5da333434d5c1819d2e280c99ae7"
}
```
