# Archive inventory — final recovered checkpoint

All 23 recovered original files are committed losslessly in this branch. See `ARCHIVE_INVENTORY.json` for original filenames, lengths and SHA256, and `ARCHIVES.sha256` for the executable manifest.

| Repository storage | Bytes | Git blob |
|---|---:|---|
| archives/root642b-other-archives.zip | 1482618 | c951f2d0b6bd99671ca20a3e3518d0051121ad68 |
| archives/pell-parts/part-00.bin | 1250000 | 7f9a4cc1cdc9c5245bb88c74d9085a1f96f1fed3 |
| archives/pell-parts/part-01.bin | 1250000 | c2d6f1635ee8c815c144c1252a3b607a7b3b3a44 |
| archives/pell-parts/part-02.bin | 1250000 | ffb3939a3a6450c90cf61567cbae876749b66731 |
| archives/pell-parts/part-03.bin | 1085655 | 11792e16025bbee2da908d25b5a2de4eed40d17b |
| archives/A350417-integrated-proof-642b-v2.zip (direct duplicate) | 105359 | 61fe7576b1b8bbeb70b575e4e37e2c06d957a322 |

Reconstruction yields exactly 23 original files, 6,314,605 bytes. The Pell parts reconstruct SHA256 095f26ffe711ddc30291a4082184a998b8cbdd13725b11a85ee7b5e222f1f577, the entire v2 packet. The bundle SHA256 is 0c0756a516b10e460a0e3bc684b3720dfb4dbbeba8148f73beb9be0e6a27b35e. The remaining archive SHA256 values are in the manifest. All original ZIP CRCs and TAR.GZ contents were checked for readability. The searchable source/evidence mirror under sources/ includes 183 original text files, exact per-file Git hashes matched the recovered transfer, and twelve standalone files are also retained from the previous commit.

No Library references required to reconstruct this checkpoint. The older Pell v1 packet (Library libfile_1eb2eb5fa86c8191a302ef540c3c2023) is superseded by v2, not copied separately. Exact files that were never archived and Lean build dependencies are outside this recovered snapshot. Do not confuse this with a fresh kernel verification or upstream proof acceptance. Read [AGENT_HANDOFF.md](AGENT_HANDOFF.md) for mathematical scope and next work.
