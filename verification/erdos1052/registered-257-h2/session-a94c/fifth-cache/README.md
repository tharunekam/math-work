# Fifth registered Erdős 1052 reduction, native Linux cache

The canonical reduction ending in `H4.R2` compiled on 64-bit Linux with Lean 4.33.1 in 4,260.888 seconds, using two Lean threads. Lake exited 0 and reported 8,992 completed build jobs. The recorded maximum RSS was 2,064,800 KiB. The timed command, working directory, exact UTC interval, source and package revisions, and artifact digests are in `build-receipt.json`. The next Lake build, started at 2026-12-09T05:15:16Z, reported `[8992/8995] Replayed OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2` in the same formal project. The original timing report is `build-timing.json`. Run `zstd -dc build.log.zst` to read the full 895,094-byte combined build log.

Each numbered part belongs to a single tar.zst archive. Its SHA-256 is `773c38628bc9d5d8141894d642afda4bc252eb43575aafc0dfcdf0997ec0b8a2`. The manifest includes the ordered part names, sizes and hashes and the SHA-256 of each of the seven members. The portable files are the original OLean, ILean, generated C, their three Lake hash companions and the original Lake trace. Lake’s generated setup JSON contains absolute compiler input paths specific to the build machine. It is outside the portable archive.

## Prepare the pinned environment

Use a private canonical Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and the remaining package revisions in `cache-manifest.json`. The upstream registered reductions can be obtained from `lefttosolve2/open-math-agents` at `f9072f63e8a39af740a81c0608f50aabc63a0d47`. The fifth source at that revision has Git blob `7bbbc376bf63a37d6ef84887b7ad1c4b46c8933f`.

Use the pinned native bootstrap at `verification/erdos1052/native-4.33.1-bootstrap` in `tharunekam/math-work` commit `71919b0c6934104a73608561533e7a5a6c8cdc3c`. Its README describes how to install the exact official Linux release, validate its SHA-256 and Lake manifest, restore all dependency revisions, and build the canonical root. The release archive SHA-256 is `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. Place the verified release's `bin` directory first on PATH. Give the four variables below absolute paths for the prepared environment and both cache directories.

```bash
set -euo pipefail
FORMAL=/absolute/path/to/pinned/formal
CHECKER=/absolute/path/to/upstream
FIRST_CACHE=/absolute/path/to/native-4.33.1-bootstrap/registered-cache
FIFTH_CACHE=/absolute/path/to/this/cache
MODULE=OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

test "$(git -C "$FORMAL" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$FORMAL/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git -C "$CHECKER" rev-parse HEAD:reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.lean)" = 7bbbc376bf63a37d6ef84887b7ad1c4b46c8933f
printf '%s  %s\n' 260e47e0d099d07fc3b11be02829604c6701c4d0e1d78d1737531ce66f35db64 "$FORMAL/.lake/build/lib/lean/FormalConjectures/ErdosProblems/1052.olean" | sha256sum --check

python3 "$FIRST_CACHE/restore.py" "$FORMAL" "$CHECKER"
python3 "$FIFTH_CACHE/restore.py" "$FORMAL" "$CHECKER"
(cd "$FORMAL" && lake build --no-build "+$MODULE:olean")
```

The first command invoking `restore.py` verifies the four prerequisite source blobs, all native archive artifacts, and all four Lake traces. The second uses an identical copy of that restorer with this packet’s fifth-module manifest. It verifies the matched Linux compiler version, source blob read directly from upstream Git, pinned project and all package revisions, archive, parts and every member before installing. It rejects conflicting existing output and calls Lake with `--no-build`. A nonzero Lake exit means this consumer has not validated the cache. The final command repeats that check directly.

## Verify an existing build without installing files

```bash
python3 "$FIFTH_CACHE/verify_bytes.py" "$FORMAL"
```

This streams the parts through zstd and compares the decompressed bytes directly to the seven original output files. Its successful run on the build machine is recorded in `byte-roundtrip.json`, covering all 38,263,787 bytes. The compressed console log was also decompressed and compared with its original. The build and byte-roundtrip receipts apply to this parent module. Registered descendants require their own checks.
