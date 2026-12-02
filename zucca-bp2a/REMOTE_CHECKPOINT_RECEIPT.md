# Authenticated remote checkpoint receipt

Initial snapshot commit: a57f9f0e4252b20c6a01212c8d910041e0369ec3
Tree: 8cad4420eaf7f2c2ae1b1c8c2d7eca4f1933a6cb
Repository: tharunekam/math-work (private)
Branch: research/zucca-bp2a-checkpoint
Authenticated ref readback matched the initial commit; recursive tree readback was not truncated and contained all 14 intended checkpoint files.

## Exact byte comparisons

- source_data.json: 3651 bytes; remote Git blob ee750d27debc9c5215be01f37008733ab11ca342 matches locally extracted compact source data. SHA256 3a11da01b0c4007da615b8ff047bd3b45292eb03e83df2c0f83302a029cc6d4b.
- archive/original_manifest.json: 5463 bytes; remote Git blob d492d0ce35d51904b4046de2aaa904819cb5efb2 matches the original ZIP's MANIFEST.json byte-for-byte.
- verify_source.py: 6232 bytes; remote Git blob e8ab2dd266495537612c3741702f13e05abe1d0c matches the locally replayed transferred verifier. SHA256 27191e987a92a6fbfc14be518c557650f679237bfedd5f1c1aa1bec3958dd638. The initial local draft was 6240 bytes (SHA256 d50e0082ec8ed6d4a322eeb10004b6a19f6d037721251e2330c9b426f2bbb90e); the committed copy removes eight blank lines between initial helper definitions only. Both versions passed the local replay. Use the committed verifier hash above for exact reproducibility.
- HANDOFF.md: 14611 bytes, Git blob 720c158c08c01bc4b750d129336619aab4a3e6a7.

## Replay of exact committed verifier bytes

Original image replay: PASS, 16 pieces, 16 unique D4 matches, nearest alternative 72 pixels. Offline replay (no Pillow/source image required): PASS with identical affine records. Compared all 16 expanded records to the original archived piece_mapping.json; every field equalled the original. Original archive SHA256 and all 30 payload hashes and sizes independently verified.

## Honest boundary

The private branch contains the complete operational source data, exact audit masks, replay code, source geometry, literature/novelty findings, coordination evidence, verification policy, completion checklist, handoff prompt and original manifest/recovery instructions. It does not contain the raw 127391-byte original ZIP, full original PNGs, or verbatim historical audit reports; those remain in the separately preserved original Library archive identified in archive/README.md. The original archive can be imported when an authorized executor can transfer its bytes normally. No solved theorem, Lean proof, fleet claim, canonical PR, merge or sponsor acceptance exists at this checkpoint.
