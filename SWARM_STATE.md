# Erdos128.erdos_128 swarm state

Existing research PR [#588](https://github.com/tharunekam/math-work/pull/588). The original worker and author retain the credit for their proof. Original source head `bd274327de363f00fbc7232d912bb2ed4b8fbe63`.

### Existing PR checker repair

CLAIMED(sess-20261209-0503-6ed6, 2026-12-09 05:10:31 UTC) — Repair and verify the generated finite independent-set decidability proof for both apex-deleted real-weight bounds on existing research PR #588, preserving the vertices, inequalities and theorem statement.

Remaining sorrys: counted by the checker on the complete candidate. Upstream publication is gated on the original registered checker and signed queue status.

The original generator failed at the fixed 34-edge decidability instance. The repaired generator changes only its declaration-local instance synthesis bound. The original hosted verifier runs on math-work PR #588 at `ec6fec73d5169c3e57248fa22ad832c4b9dfd9a4`.

PR #588 source `8887557d2ee28b2b24ed5ce4369a05d2398e5a24` includes the corrected generator. All 13 generated files passed the source comparison. The seven-leaf exact-rational verifier passed for both bounds. Lean passed the repaired finite-set regression. Replay of the full generated transfer theorems is pending.
