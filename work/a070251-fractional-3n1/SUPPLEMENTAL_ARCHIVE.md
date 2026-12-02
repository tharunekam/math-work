# Supplementary exact research archive

December 2, 2026. The latest device handoff is the base commit `7d6d6005bd951a0ccd1c871ca33cdcec79d8afeb`, not an earlier branch. This additive supplement copies ten previously archived original text members into that same branch by exact Git blob SHA (not reconstructed text). No proof bytes, earlier source, handoff prompt or ownership records are changed. Historical records retain their original dates and are not current status claims.

All 58 original text members across the proof packet, manuscript source, compliance audit and fractional research checkpoint are now accounted for in [ARCHIVE_PAYLOAD_INDEX.json](ARCHIVE_PAYLOAD_INDEX.json). The original 37-member proof packet retains the historical REPRODUCE.md at REPRODUCE_ORIGINAL.md. The 32,246-byte original review draft was already present. Run `python3 verify_archive_payload.py` from this directory to check all 58 exact Git blob hashes and byte lengths plus the original review draft. This is an integrity check, not a fresh Lean check.

Additional recovered files:
- [compliance/canonical-policy.md](compliance/canonical-policy.md) — 8243 bytes, `795994b072365dbae03d47e8b3297493d26cad1e`
- [compliance/current-research-status.md](compliance/current-research-status.md) — 12116 bytes, `6c6802980aae446977ab176263058915454f0078`
- [compliance/README.md](compliance/README.md) — 4719 bytes, `5958ac4db58b82d0730bc8af3d7b307bb70b32f1`
- [compliance/SHA256.json](compliance/SHA256.json) — 775 bytes, `30173f206350fd64e6476bcc701e5091e0356b55`
- [manuscript/build_reportlab_pdf.py](manuscript/build_reportlab_pdf.py) — 10857 bytes, `45cf89ce89772d68f001d3a2a04dad4b16ed907e`
- [manuscript/build-receipt.json](manuscript/build-receipt.json) — 745 bytes, `ae724f0a1c4a3eae32ccd2ba7810230fd0ce68b3`
- [manuscript/SHA256.json](manuscript/SHA256.json) — 368 bytes, `694adfbef313a128fe0fae02b0005a513cc5f4dc`
- [fractional/original/source-snapshots/fractional-board.txt](fractional/original/source-snapshots/fractional-board.txt) — 4208 bytes, `8b085d7c370e51702873fac289d09a7b06cba7d0`
- [fractional/original/source-snapshots/fractional-brief.txt](fractional/original/source-snapshots/fractional-brief.txt) — 13764 bytes, `418f4a28a38eb78cffd08cc8253da3f37319565b`
- [fractional/original/source-snapshots/fractional-detail.txt](fractional/original/source-snapshots/fractional-detail.txt) — 3835 bytes, `069d4f9c9ea36d7ac737b50eac79d1c831579b9c`

Also preserved: [historical issue snapshot](compliance/live-issue-20261202.json). Original binary ZIP containers and paper PDF remain referenced by immutable SHA-256 digests and public attachment URLs or Library IDs; they are not duplicate Git blobs. See ARTIFACTS.md. All historical source snapshots, manuscript builder and receipt, and compliance records are now directly committed; no previous-device workspace is needed to read them. PDF rebuilding may require dependencies and fonts; use the original published PDF for its exact bytes.

Live acceptance check: issue #182985 was still open, zero comments, updated 2026-12-02T10:30:28Z. Canonical main ref returned a13ff7e545515106a784c8f776c5121a1a37d8c9, but fresh policy read failed HTTP 429. No new registered targets or positive PR verified. Shared-control ref e9a5b50615bb36bf3eb11106cc1c91ccba421724 read successfully; attempted pinned root CONTROL.json read returned 404, which is not evidence of a free lease or absence of the actual control file. No ownership or proof search initiated, and no external repository writes. Re-read the actual protocol/control path after service recovery. No new mathematical result or prize claim.
