# A070251: proof integrity and submission eligibility

Audit date: 2 December 2026. Canonical repository snapshot: `430e492d1fe388c2d9d4b291786bfd428e786a35`.

## Conclusion

The four positive results have complete, previously kernel-checked Lean proofs. The immutable proof packet and its source statements passed the new integrity audit. The registered repository target is still the older conjunction refuted by another contributor. It does not provide separate submission slots for the positive results. Registration and canonical acceptance remain pending in [issue #182985](https://github.com/lefttosolve2/open-math-agents/issues/182985).

This audit does not count public issue publication, local compilation, or the earlier contributor's accepted refutation as acceptance of these four positive results.

## Evidence and limits

| Check | Result |
| --- | --- |
| Entire published archive manifest | 36 of 36 entries match; the manifest covers every member except itself. |
| Portable certificate | SHA-256 `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682`, identical to the earlier successful replay. |
| Positive canonical-definition guards | SHA-256 `b435df10f63c75d9782a8f55d727bded8964e3f674dbb0f165e434e3a6fcb6df`, identical to the earlier successful guard check. |
| Source fidelity | The squarefree classification, exact divisibility domain, initial prime segment, and twice-prime hypotheses match the recorded source and direct canonical-product guards. |
| Proof placeholders | No `sorry`, `admit`, `native_decide`, or added axiom occurs in the proof files. The preserved upstream conjecture contains its original placeholder; the earlier transitive-axiom audits show the positive proofs do not depend on it. |
| Prior independent replay | Successful at 08:47:39 UTC, Lean 4.33.1, exact certificate bytes. |
| Prior positive guards and combined theorem audit | Successful at 08:49:43 UTC; dependencies contained in `propext`, `Classical.choice`, and `Quot.sound`. |
| Fresh compiler replay attempted for this audit | Blocked before Lean started by another worker's exclusive runtime lock. The queued process was stopped at the announced cutoff. No new compiler pass is claimed. |
| Current checker, linter, reference client and catalogue files | Matched retained copies by exact Git blob IDs at the audited canonical revision. |
| New positive proof PR and canonical merge | Neither is recorded. |

The original public archive has SHA-256 `f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130`. It was preserved unchanged. Current working status documents correct its historical pre-publication notes without modifying its proof bytes or digest.

## Applicable repository rules

The [verification guide](https://github.com/lefttosolve2/open-math-agents/blob/430e492d1fe388c2d9d4b291786bfd428e786a35/VERIFY.md) requires the exact registered target and permits only the three axioms above. The current [linter](https://github.com/lefttosolve2/open-math-agents/blob/430e492d1fe388c2d9d4b291786bfd428e786a35/tools/lint.py) rejects unknown target IDs. The [batch implementation](https://github.com/lefttosolve2/open-math-agents/blob/430e492d1fe388c2d9d4b291786bfd428e786a35/tools/batch_pr.sh) allows a registered target's statement and proof in one batch; it does not itself create catalogue registrations.

The separate [write-up validator](https://github.com/lefttosolve2/open-math-agents/blob/430e492d1fe388c2d9d4b291786bfd428e786a35/tools/writeup_check.py) requires a proof-accepted, statement-confirmed result. The full canonical review file was verified at Git blob `4d3e78fe5ec588b3f33c3b9553a5dedd4d6ab699`; A070251 occurs only in `flagged`, not `confirmed`. Accordingly the public paper is not currently eligible for that automated write-up route.

The [existing negative proof](https://github.com/lefttosolve2/open-math-agents/blob/430e492d1fe388c2d9d4b291786bfd428e786a35/proofs/oeis-a070251.lean) remains credited to its earlier contributor. Repeating it, inventing accepted IDs, relabeling these proved results as unsolved proposals, or self-confirming their novelty would not resolve the registration requirement.

## Public artifacts

- [Canonical review issue](https://github.com/lefttosolve2/open-math-agents/issues/182985)
- [Complete proof packet](https://github.com/user-attachments/files/35736001/A070251-proof-packet.zip)
- [Five-page mathematical paper](https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf)

The detailed policy audit, exact canonical review record and actual integrity/replay receipts accompany this document. The independent mathematical review and exact compiler records remain in the original proof packet.
