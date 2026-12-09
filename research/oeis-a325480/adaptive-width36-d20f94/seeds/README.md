# Width 36, owner seeds 26–34

The nine archives here contain 641 generated Lean modules: 316 local dictionary modules, 316 offset-range proof modules, and nine seed assemblies. The source trees come from W9061626's immutable math-work checkpoint 09832ac96c2a434832747c8c992aa26eee8cfcbe. Session sess-20261208-2247-d20f94 reconstructed the serializer, generated the nine previously unarchived seed packets, and compared each packed proof word with the original transcript.

Every archive, its manifest, and the 71 per-offset decoder records for its seed reproduced byte for byte in a second independent output directory. The worker's original seed-25 gzip archive also reproduced exactly. The 639 additional offsets account for 108,805 tree nodes. Together with seed 25, the complete source inventory contains all 710 prescribed offsets and 116,589 tree nodes.

| Seed | Groups | Offset range | Tree nodes |
|---:|---:|:---|---:|
| 26 | 27 | 0–70 | 9,114 |
| 27 | 24 | 0–70 | 8,117 |
| 28 | 25 | 0–70 | 8,404 |
| 29 | 31 | 0–70 | 11,077 |
| 30 | 31 | 0–70 | 10,530 |
| 31 | 41 | 0–70 | 14,331 |
| 32 | 44 | 0–70 | 14,821 |
| 33 | 46 | 0–70 | 16,001 |
| 34 | 47 | 0–70 | 16,410 |

## Empty lookups

The original serializer takes a maximum over the accessed keys to size its perfect hash table. Three groups have an empty key list and zero tree nodes. For precisely those cases the recovered generator emits a constant-empty partial oracle, with an explicit Lean authenticity proof. The tree input and pivot order are untouched. The affected half-open ranges are seed 32 [35, 36), seed 33 [33, 34), and seed 34 [34, 36). Each position repeats a prior owner's offset.

## Reproduction and scope

Use the README and SHA256SUMS inside portable-adaptive-generator-complete.tar.gz. The generator checks its original inputs, builds in isolated directories and verifies every emitted source against the raw archive. The independent decoder uses the expression from Owner36LookupBlocks.nextChoice at worker blob dced5f3d5e0c359857b6576e87dff12fd60f90c4. A negative control flips one bit and detects a mismatch at the first affected pivot.

Each seed directory contains its canonical archive, source manifest, generation readback, and the independent per-offset decoder receipt. Nine-pins lists the exact canonical hashes used by native jobs. Registered-nine records the aggregate and the two-run comparison. Native dictionary verification and native offset theorems have their own receipts. The ten-seed registered H2 still requires a clean stock verdict.
