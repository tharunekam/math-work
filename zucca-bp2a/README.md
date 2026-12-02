# Zucca BP2a research checkpoint (private)

**Start with [AGENT_PROMPT.md](AGENT_PROMPT.md), then read [HANDOFF.md](HANDOFF.md).** This is a standalone handoff for the exact historical $1,000 BP2a challenge. The target is still unclaimed and unsolved; the source audit is complete. No proof, canonical PR, merge or prize award is claimed.

Files:
- AGENT_PROMPT.md — ready-to-paste device-independent agent prompt, with Git clone commands.
- HANDOFF.md — full agent execution prompt with ownership, mathematical plan, Lean and publication gates.
- CONTINUATION_PROMPT.md — full saved continuation instructions (historical snapshot).
- ACCEPTANCE_RUNBOOK.md — the original detailed acceptance checklist, preserved byte-for-byte.
- SOURCE_MODEL.md — exact geometry, 16 transforms and source interpretation.
- source_data.json — all exact affine records encoded compactly, with all 8 source B raster masks, base mask and shared A RGB interior.
- verify_source.py — Python 3 standard-library replay; optional Pillow to compare original image. Run from this directory: python3 verify_source.py --output expanded_mapping.json . For original source comparison: python3 verify_source.py --source-image bp2gen.gif --output expanded_mapping.json .
- LITERATURE_AND_PRIOR_ART.md — consolidated findings with original citations, limitations and unresolved geometric bridge.
- VERIFICATION_POLICY.md and COMPLETION_CHECKLIST.md — exact trust/acceptance rules and status.
- coordination_history.json and verification_receipt.json — historical claim failures and local source replay.
- archive/ — **complete original binary [ZIP](archive/Zucca-BP2a-research-checkpoint.zip)**, all 30 original hashed payloads (including original PNGs, full historical audit reports, source scripts and claim receipts), exact manifest, verification/extraction script and image provenance. No Library access or earlier chat is required. The ZIP is byte-for-byte identical to the original.
- ARCHIVE_TRANSFER_RECEIPT.md — exact archive integrity and transfer evidence.

This branch may be used as a private research checkpoint only. Do not mistake it for active fleet ownership, a registered target, a canonical contribution, or a mathematical solution.

## Restore the full original checkpoint on any device

Run from the `zucca-bp2a/` directory. The extraction destination must not already exist.

```sh
python3 archive/verify_original_archive.py archive/Zucca-BP2a-research-checkpoint.zip --extract-to /tmp/zucca-bp2a-original
python3 verify_source.py --output /tmp/zucca-expanded-mapping.json
# Optional original image replay (requires Pillow):
python3 verify_source.py --source-image /tmp/zucca-bp2a-original/sources/bp2gen.png
```

The original source documents are historical; where they describe archive availability, claims or toolchain, use the current GitHub branch and fresh live protocol instead. This commit preserves all known research, not a solved theorem.
