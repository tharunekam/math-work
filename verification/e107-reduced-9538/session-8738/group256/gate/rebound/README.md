# Group256 gate with the immutable peer Root candidate

This directory is a separate revision of the frozen, independently reviewed
Group256 gate in its parent directory. The complete driver is byte-identical:
`324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66`.
Only the Root source binding, explanatory provenance and workflow source routes
change. All ten Group256 sources, Quadrant, five literal audit contracts,
canonical ancestors, trusted inputs, compiler flags, fresh-kernel rules,
timeouts, action pins and runner resources remain unchanged.

The peer-owned Root is pinned at
`ae6d33ac2615c421cf86405e6ba7f2945247c779`, with source SHA256
`e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2`.
Its independently reconstructed change expands 128 private leaf values at their
sole uses. Every other byte, including all public contracts and proof data,
remains unchanged. This reduces the local-definition count from 410 to 282,
within the unchanged current limit of 300. The original Group256 source manifest
and source checkpoint `b5012b2d734fa405d1414527f566b47cf9d79d0d` are preserved.

All seven stages passed the unmodified `cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a`
linter with exit code 0, no errors and empty stderr. These are static checks.
The unchanged first stock-root stage must elaborate and check the peer candidate
before descendant work begins. No prior Lean, kernel, Group256 or complete-root
acceptance is inferred from either source review or lint.

The coordinator compared the 109 bound tool/data/canonical inputs and complete
tools tree against subsequently observed upstream commit
`b91f71606d8d9939e7af985a31ccbe36a5a54818`; every relevant input is identical.
The gate retains its stable `cbfc` execution pin. Eventual publication still
requires a fresh then-current upstream check.

`build_peer_root_gate.py` verifies the frozen parent packet, both independent
source reviews, the native peer readback, the seven-stage lint receipt and the
current-input comparison. It preserves inverse request/workflow diffs, all
twelve source contracts and fourteen bounded ancestry tests. It executes no
Lean, kernel, Git mutation or workflow. The initial request is disabled. After
independent review, the coordinator may use `--enable-reviewed-request` to
prepare the exact enabled request for the sole Git steward's activation.

The draft workflow routes execution to this directory, keeps the complete parent
gate in its sparse checkout and upload for historical evidence, and binds the
peer Root source read-only. No file under `.github/workflows` is written here.
The final immutable run artifact remains the authority for stock and native
acceptance of precisely the interval `[256,366)`.
