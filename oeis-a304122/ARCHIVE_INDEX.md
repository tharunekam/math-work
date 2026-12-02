# Prior artifact inventory

The full research history was recovered from seven local archives. This index identifies original archives and their SHA-256 hashes so any copy can be verified. The private Git branch is the continuation workspace. Original historical coordination snapshots and unpublished proposals are deliberately not executable or authoritative; never apply them. The uploaded source/evidence files are the operational handoff. Test counts are historical unless explicitly rerun.

| Original archive | Bytes | SHA-256 | Scope |
|---|---:|---|---|
| sun-a304122-research-checkpoint-2026-12-02.zip | 169757 | 5ebdfe55e667784c3c7b98fa74acca072c44933de3016a50e916488331d66f2a | source review, exact published examples, historical coordination |
| sun-a304122-published-table-audit.zip | 5050 | a5804b831c8dec43717c98f4ca5c7a66ebf174f8748f0fe95ee35dd312148650 | 90 published terms |
| math-cover-certificate-toolkit.zip | 36244 | 81b0f099640caa85e5099473fbb8b55e82198826b11553cd751b7bf7391eca63 | initial generic solver |
| cover-sparse-extension.zip | 35061 | 3b241169695b9491a2a7b92b8355ef1d17f89c69de3a4280bc17d55cbb2ab3e2 | primary cover + sparse exceptions |
| cover-bounded-extension.zip | 48325 | 634d47b1200724a600a854a85e3090ea1640f2ccec6e2f2d6a14ff615395e0e0 | bounded CRT solver |
| cover-segmented-extension.zip | 53404 | 76b027664e77fe8e2ab20d7d063901749c6f66f6d725ba5509d5fa1e63d6cafb | consolidated latest generic toolkit |
| cover-external-guard.zip | 7406 | 448ff0ef71dca6a5dacde087eea038e23e7ec1882ec03bfbe3e0e411ee2d9882 | independently implemented statement guard |

All seven exact original archive files are committed in [archives/](archives/), with SHA256SUMS and a standalone standard-library integrity verifier. Each archive was checked locally and matched to its remote Git blob SHA before the branch update. Together the archives contain 120 original file entries (including overlapping versions and six internal manifests); 111 manifest-listed payload hashes were verified. The published table audit has no embedded manifest but its full ZIP SHA-256 and CRC were checked. No previous conversation, Library access or local file is required to recover these archives. Prefer the latest consolidated sources and external guard; earlier revisions duplicate most of the same code. See HANDOFF.md for exact mathematical and coordination instructions.
