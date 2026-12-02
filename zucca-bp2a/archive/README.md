# Complete original research archive

The exact original binary is now committed in this directory as [Zucca-BP2a-research-checkpoint.zip](Zucca-BP2a-research-checkpoint.zip). It is not a reconstructed ZIP. The full original historical record is available from the private Git repository, including all source PNGs, exact mappings, original Python scripts, original full audit reports, claim-failure receipts, and the original HANDOFF.md and VERIFICATION_POLICY.md.

- Bytes: 127391
- SHA-256: d78d68ab6cfdb1b46be9214aa2009c84f5bcab6a1b8d29edfac25225728a8387
- Git blob SHA: 62bb5d96b262f94fd7c63ec42ed40125696063b8
- ZIP members: 31 (30 payloads plus MANIFEST.json)
- All 30 original payload sizes and SHA-256 hashes verified before transfer.
- original_manifest.json is byte-for-byte equal to the ZIP's MANIFEST.json.

No original device, Library access, or previous conversation is needed. Historical backup: Library file libfile_8d8c113c4f548191a53b2cb2efb8a29e version 0 and conversation attachment file_00000000c93481f588064df04cccd7ff. These are fallback references only.

## Verify and extract

From the parent zucca-bp2a directory:

```sh
python3 archive/verify_original_archive.py archive/Zucca-BP2a-research-checkpoint.zip --extract-to /tmp/zucca-bp2a-original
python3 verify_source.py --output /tmp/zucca-expanded-mapping.json
# Optional original image replay (requires Pillow):
python3 verify_source.py --source-image /tmp/zucca-bp2a-original/sources/bp2gen.png
```

The archive verifier compares the archive size and SHA-256, verifies the manifest and all payload sizes and SHA-256 values, and extracts only the exact expected member names. Pick a new extraction directory if the example path already exists.

Use the current top-level AGENT_PROMPT.md and HANDOFF.md as the controlling handoff. Archived instructions reflect historical state and must not be mistaken for current ownership, current toolchain availability, or current prize terms. Original source reports are preserved unmodified.

The primary data and offline audit needed for mathematical work are also in the parent directory. Source image URLs, original PNG hashes and reconstruction method are in source_provenance.json. The original PNGs are inside the ZIP; no remote image recovery is needed for replay. If recovering author GIFs separately, verify original RGB identity and preserve provenance. A source audit is not a proof or canonical submission.
