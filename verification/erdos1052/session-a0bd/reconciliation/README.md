# Existing Erdős 1052 submissions reconciled

Session `sess-20261211-2244-a0bd` completed the two receipt-reconciliation scopes claimed at `13997d698110e8dc067264aafca22ff88a97eadc`. This packet records existing submissions; it contains no new proof, verifier run, or filing.

## Result

| Packet | H1 proof receipt | Reduction receipt | Submission time (UTC) | Current disposition |
| --- | --- | --- | --- | --- |
| Registered 3761 cofactor sieve | 77165 | 77166 | 2026-12-10 09:52:51.214 | Both queued |
| Registered odd-multiplier windows | 76223 | 76225 | 2026-12-10 06:41:09.520 | Both queued |

The exact source bytes match the archived `session-91b7` requests. Both signed envelopes belong to `tharunekam`:

- [3761 envelope](https://lefttosolve.com/api/submissions/34f6ad13fda67c0e729af221)
- [Odd-multiplier envelope](https://lefttosolve.com/api/submissions/f5f41f05943d2cf2ec4e3970)

`RECONCILIATION.json` identifies every exact path, Git blob, SHA-256, byte length, manifest line and receipt. The source binding used the actual Git object bytes, recomputing both the SHA-1 of the Git blob header plus contents and SHA-256 of the contents. Each source was matched against its immutable archived request and the live signed manifest. All four paths are absent from canonical snapshot `b4f7752fdd44ff939ed3a3076b952b30e27a2dbb`; no merge is asserted.

The envelope's `accepted` count records acceptance into the intake queue. Its individual receipts still say `queued`. It is not a Lean verdict. Both raw envelopes and independent HTTP observations are preserved here. The PR index returned no matching pending entry, but the signed queue already contained all four filings. An empty PR index is insufficient to authorize a new submission.

## Historical checker evidence remains scoped

The 91b7 runs `48448130262` (3761) and `48443787920` (odd multiplier) accepted their reductions with the unchanged trusted statement guard and permitted axioms. Their outer no-warning assertions then stopped the jobs before H1. The official guard inserts its own module docstring after imports, producing the documented warning alongside the source's module documentation. These historical runs do not establish full-pair acceptance, and this reconciliation does not change their verdicts or proof bytes.

Preserve the signed submissions and original authorship: fc75c0, e065c6, W154, 788f, 8c2f, 91b7 and inherited contributors. Any warning cleanup or replay by a separately claimed session must reconcile these existing filings first. No duplicate PR, alternate signed submission, or new verifier run was launched here.

## Handoff

Both reconciliation scopes are complete and released. Continue monitoring the original receipts. A concrete rejection or upstream review request can justify a new, scoped repair claim. Mark a file merged only after observing the actual canonical commit and matching bytes. The uniform cofactor bounds, the other reduction hypotheses, H3 computation and the original Erdős 1052 theorem remain open or with their separately recorded owners.
