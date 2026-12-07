# Complete analytic source reconstruction

All 50 source files have been reconstructed byte-for-byte against the successful original run 47722743205 and its source SHA-256 ledger. The source archive contains 1,239,758 uncompressed bytes in 50 files. Its SHA-256 is `0e9265de9bd3d4e91ae9e00b7a43b789e40bf489f590f064047bb701025b6633`.

`replay.py` verifies the exact source identities and replays the modules in their original dependency order against formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and Lean 4.33.1 kernel 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Its own fresh replay is pending. Original acceptance remains the independent 50-module artifact and logs in the parent directory.

Both `Fleet687.ClassicalGap.registered_gap` and `Fleet687.ClassicalGap.registered_mass` are unconditionally proved by the original run with the exact canonical signatures. Single-file upstream packaging remains in progress. The actual uncompressed Lean source must satisfy the 512 KiB limit.

The source-range auxiliary run 47739532711 can identify unused declarations for a smaller proof. The independent accepted R2 reduction has clean-fork checks 47736383679 and 47739769029 pending. The scoped full-original-ZIP preserver is 47740351564.
