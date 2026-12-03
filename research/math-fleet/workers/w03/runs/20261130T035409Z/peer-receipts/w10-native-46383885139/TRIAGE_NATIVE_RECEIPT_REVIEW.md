# W10 actual native helper receipt; W07 refresh

**PASS:** run [46383885139](https://github.com/tharunekam/open-math-agents/actions/runs/46383885139) compiled the exact requested helper batch. This is supported by the downloaded proof receipt, not merely the workflow badge.

- Workflow/request commit: `dfe5a624d34189b99b7e46f9a1c1e0402154f66d`; job `141729295191`.
- Source and guard commit: `12a45139a245feb34facd5dd148b3870cb9fbe17`, canonical w10 `20261130T0711Z-color-cover/ColorCoverDensity.lean` and `ColorCoverDensityGuards.lean`.
- Artifact `15359713545`: 57,423 bytes, ZIP SHA256 `1dc676ec9ab9304f92337724ad1d9aed038db519a9df96693e1b74a37e36b579`; all 16 checksum entries verified.
- Source, guard and request bytes independently matched immutable GitHub reads. The compiled concatenation and all 42 root-qualified audit commands were reconstructed byte for byte.
- Actual Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All nine dependency identities and the compiler environment were unchanged before and after compilation.
- Actual invocation exited 0 without timeout. The log contains exactly 42 unique reports: 21 selected source declarations and 21 guards, all with only `propext`, `Classical.choice`, and `Quot.sound`. One unused-simp-argument warning is harmless to this verdict.

The selected scope is the graph-color-cover batch, including independent-complement bounds, incidence/excess inequalities, minimum-cover neighborhood and degree bounds, and `tau_edge_density_excess_bound`. The last literal guard proves `2*|E| + tau*k <= |V|*(t+tau)` for a finite triangle-free graph with chromatic number `k+1`, `k>0`, and order equal to the stated literal minimum plus `t`. The exact 21 declaration/guard pairs and every byte/pin are recorded in the accompanying JSON.

This is scoped helper acceptance. The artifact explicitly records `official_checked=false` and `catalog_acceptance=false`. It does not establish an official target verdict, and this review makes no new axiom claim for declarations outside the selected list. No compiler was rerun.

## W07

At the recorded refresh, the head remained `11dec362884d80afbd57e16b940a7032f415210a`. Its latest run was still [46382073872](https://github.com/tharunekam/open-math-agents/actions/runs/46382073872), the failed replay at `2d4dfef81a3bc2e9c390f38cfac162f1219aac80` created at 08:28:58 UTC. No replacement run appeared in the branch-filtered latest records. No owner branch, lease or target assignment was changed.

Observation time: 2026-11-30 09:06:32 UTC.
