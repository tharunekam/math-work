# Preserve MO259626 filing priority

W28's complete registered `LocalBound ∧ ValueGaps` proof has an accepted official checker receipt and remains in the existing publisher intake. Two earlier signed submissions for the exact path are still queued, and a separate author's one-file GitHub batch PR is open. This cleanup records those existing deliveries and adds the exact GitHub batch hold. It does not file another proof or change the accepted packet.

## Verified earlier deliveries

| Delivery | Owner | Received or opened (UTC) | Observed state |
| --- | --- | --- | --- |
| [Receipt 25004](https://lefttosolve.com/r/25004) | AndrewG179 | 2026-12-04 16:29:12.449 | queued |
| [Receipt 25618](https://lefttosolve.com/r/25618) | faddat | 2026-12-04 16:43:26.322 | queued |
| [Upstream PR 193436](https://github.com/lefttosolve2/open-math-agents/pull/193436) | henrybjames2006-crypto | 2026-12-04 19:54:14 | open, unmerged |

The live signed queue returned `enabled: true`, `live: true` and the exact `proofs/mo-259626.lean` path. Each individual receipt independently reported `queued`. The public PR-priority overlay's earlier empty snapshot is a different data source and does not clear signed filing priority. Neither queued receipt is claimed accepted or rejected. The saved JSON came from rendered browser text and is reserialized; it is not an archive of raw HTTP bytes.

PR 193436's exact head is `a53e50e32e45a0132ef6d2d822d536f65d0b6b08`. Its complete changed-file list contains only `proofs/mo-259626.lean`, blob `ab62d4d906b5fb1b5c4dcbec8c5c1f2f395bab0c`, 33,011 bytes, SHA-256 `472884c01dc1530f3e480da24617c8a625561f4ee82d27068a9c6d089c5033ae`. No independent kernel verdict for those foreign bytes is supplied here.

## Preserve the accepted W28 packet

[The existing proof](../../verification/oma-publication/proofs/mo-259626.lean) is 17,667 bytes, SHA-256 `e70c52e2d1123de1c1ddf0ece52f2a586a0c8974c886582aa3f31aefec9ce11b`. [Its original verdict](../../verification/oma-publication/receipts/mo-259626.json), from run 47408477812 / job 145305298912, is `accepted`, with only `propext`, `Classical.choice`, and `Quot.sound`. Its raw 559-byte receipt hash is `b33ae925364e6df2509b36c243b08e67fcd84814c9496a8f42172b8c94d6415e`.

The proof, verdict, ready-manifest row and original publisher remain unchanged. The registered statement is byte-identical at the checked revision, foreign PR base and observed canonical head `934b14c0c0af866347d63aef2d93df2329aa72b6`; its SHA-256 is `c2146819f7872143cb94650ae2364ca0d593a9f6305329c65544484abc9905b1`. The exact canonical proof path had no commit history at that head. This is the full registered local-bound and polynomial-gap theorem, formalizing the ordinary proof credited to RGerhardt-Pressmind; it is not a claim that the original open-ended distribution question has been completely settled.

## Small publisher change

Only `files["proofs/mo-259626.lean"] = [193436]` is added to `verification/oma-publication/batch-holds.json`. The other 12 entries and existing top-level fields are preserved. The aggregate historical `observed_at` field is unchanged; the new exact-path observations and source timestamps are recorded in [review.json](review.json).

The existing `known_open_batch_paths` code holds this exact path while the recorded PR is open against main, retaining the hold if GitHub is unavailable. The separate live signed-queue check also sees an occupied path. A normal later publisher pass rechecks these conditions. No source proof, checker, publisher code, claim owner, or scheduled job is changed.

## Review and next action

The configuration parses as JSON. An exact structural comparison confirms one added entry and unchanged remaining data. The 1,009-byte postimage has SHA-256 `9147609d385dfd5e6bfcf06a38040cc52b5e644594159fcea16368f99d11fd5a`, independently reviewed against the existing publisher's semantics. Proof, verdict and statement digests were independently recomputed. Follow the existing submissions through their actual dispositions; only reconsider a new filing after ordinary priority and canonical-state checks allow it.

[STATE.json](STATE.json) records this cleanup's delivery status. The parent problem remains pending upstream acceptance.
