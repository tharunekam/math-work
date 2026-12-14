# Immutable source publication verified

Reviewer: `/root/audit_prs`, session `sess-20261214-0600-3beb`.

**The published source closure matches the independently reviewed bytes.** Source commit `2312f9a7bcd3328bc75be8c90b0eb0c343f15e9f` was fetched natively; its root tree `45d26923dbb20a16a8e30202faf503428dc221a9` agrees with the independently retrieved GitHub commit record.

All 101 entries in the generated-file manifest, totaling 396,888 bytes, match their local inspected bytes, SHA-256 values, byte counts, and immutable remote Git blob identities. The broader review binds 112 paths, additionally covering the construction audit, manifest, original canonical files and copies, exact guards, and unchanged foundation/adapter sources. Lean source paths are regular `100644` files; no unknown Lean source is present in either owned row directory.

The construction audit was directly read back at the immutable commit: 20,467 bytes, SHA-256 `b6049abdcb7111c17135b78e9f1326ef6174b889fcbb4caa0200f7e56ecc3179`, Git blob `ad8499593b72b2fc41d6a1531217822c9a0a6b06`. The generated manifest was also directly read back: 26,749 bytes, SHA-256 `57634a131392a4f13b338e4adfc023a1e743a6d198860791505b89a3e0ead7c8`, Git blob `700e8f58867b8186b34dba7184f812479eacbfd7`.

| Row | Exact identity | Original canonical blob | Published proof subtree |
| --- | --- | --- | --- |
| 710 | ordinary base 12589, table index 354 | `f3892a74fc1b9f3132e8af3d75c97e18e9d7d47b` | `4b4b88207b9801009071ef2bfe4424f3b55bd45d` |
| 712 | ordinary base 4001, table index 39 | `f3490d2f659284bb2b1d26076350d3360a2c60e5` | `bc5084a72467938d0b03ab3e7bc40d25953f137a` |

Both canonical original files and both explicit guard files were independently fetched from that exact remote commit, checked against their Git blob identities, and compared byte-for-byte with the previously reviewed originals/guards. The published originals still match the original `61fa3e91347285df3e135ed9ecc204f34b9a0f56` SHA/blob pins.

Each published row contains exactly 30 proof source modules: Data, Initial, 27 consecutive segments, and Assembly. Its complete project import closure contains 33 modules after adding the unchanged numeric foundation and two adapters. The root includes all 32 original Init imports, and each explicit guard imports only its Assembly. The required 69-command/34-compile/34-replay/36-input native gate remains unchanged.

This review performed no Lean execution and made no shared branch mutation. It verifies source publication and routing; the actual native proof result remains a separate required gate. It does not claim the whole H3 obligation, the Erdős 1052 root, a stock verdict, or an upstream merge. Complete per-path bindings, graphs, and direct-readback metadata are in the companion JSON.
