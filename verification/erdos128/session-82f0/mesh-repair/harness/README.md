# Isolated MeshNodes repair verification

Session: `sess-20261211-2255-82f0`. Ownership is the narrow branch-ledger claim `repair-meshnodes-composition-bridge`; the separate D1 operations lease and active full-D1 run remain unchanged.

The immutable original `harness/run.py` is copied here with only the request kind, scope labels, `alpha` to `repair_scope` bookkeeping, and a narrower owned source-prefix allowlist changed. `common.py`, `prepare.py`, and `pins.json` are byte-identical to accepted control commit `32d9304523068a7ce8befc6c5cf74dddf3ad68b6`. `scope-copy.diff` and `scope-copy-review.json` enumerate every runner change and the exact reverse comparison. Compiler flags, source/object hashing, fresh kernel replay, independent contract, raw streams and named standard-axiom checks are unchanged.

Requests use kind `E128_MESH_REPAIR`, `repair_scope: repair-meshnodes-composition-bridge`, the original five short module names and a separately written `E128Expected82f0` contract. Sources are read by immutable Git commit from the new `MeshRepair/` path and staged in an independent build directory. Every compile and kernel command remains bounded at 1,800 seconds in the frozen request.

`workflow.draft.json` is an inactive draft for the claimed `.github/workflows/erdos128-mesh-repair-session-82f0.yml`. It triggers only the exact E128 branch and its own workflow/active selector, uses read-only repository permissions and independent immutable concurrency, and always uploads original raw evidence. No live workflow or active selector is created by this source checkpoint. The full E128 theorem and any upstream stock result remain outside this repair.
