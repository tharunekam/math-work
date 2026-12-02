# Immutable original research archives

These seven ZIPs are exact byte-for-byte copies of the recovered research bundles, including superseded solver versions, test logs, original manifests, fixtures, source reviews and historical coordination records. They are deliberately separated from the current runnable sources. Prefer the current ../AGENT_PROMPT.md and ../HANDOFF.md when continuing.

**Historical only:** the original checkpoint includes old coordinator state and an unpublished lease-acquisition proposal. Do not execute or apply these snapshots or treat them as ownership. Always refresh the official registry, current scope and site claim. No archive constitutes a proof, Lean acceptance, or prize award.

Run from this directory or from the parent using `python archives/verify_archives.py`. The verification uses standard library only and does not extract or run any archived program. It checks exact ZIP SHA-256, CRC, and all six embedded manifests. The original table audit has no embedded manifest.

Transfer audit: 7/7 local archive digests matched the recorded SHA-256 values, all 120 file entries passed ZIP CRC checks, and all 111 payload entries in the six embedded manifests matched exact byte counts and SHA-256. All seven Git blob SHA values returned by the GitHub connector matched the locally computed Git blob hashes. This is archive integrity verification, not mathematical proof verification.

See ../ARCHIVE_INDEX.md for original sizes, SHA-256 and purpose.
