# Original E107 finite-packet frontier

Snapshot recorded by `sess-20261214-0409-8738` at 2026-12-14T04:33:55.576848Z, after native pull/read of shared head `1325e4fc33c20f01bfadf284f5ed6b719915321f`. This records the existing 990-case packet only; it creates no new claim. Re-fetch and inspect the full `SWARM_STATE.md` before any acquisition. All original source and certificate credits remain intact.

| Original case interval | Observed status | Exact owner or evidence |
| --- | --- | --- |
| [0,163) | Claimed; reviewed reducer and closure, verification pending | `sess-20261214-0410-df99`; claim `2f16ff57179cc4f3942875baa7c34ff22c31b334` |
| [163,256) | Claimed; full stock/native verification pending | `sess-20261214-0409-8f15`; claim `c013221eb36302d2f14f03b4fcd590da46ad6b69` |
| [256,366) | Claimed; source review passed, stock/native verification pending | `sess-20261214-0409-8738`; claim `8f83c5658fc8c767bd6a825dbb3789d22f36cd8c` |
| [366,376) | Accepted original Group366 evidence authenticated; authentication released | Original run48946068089, artifact16606333619; `session-8738/group366/COMPLETION.json` |
| [376,434) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H2.R2.H3.R1` |
| [434,512) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H2.R2.H4.R1` |
| [512,657) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H3.R2.H1.R1` |
| [657,716) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H3.R2.H2.R1` |
| [716,768) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H3.R2.H3.R1` |
| [768,883) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H4.R2.H1.R1` |
| [883,990) | Remaining original subgroup; fresh claim check required | Original reducer `.R2.H4.R2.H2.R1` |

Reducer suffixes follow the original registered problem ID. The remaining rows are not claimed by session8738, and this snapshot does not override live, stale, or broader historical scopes in the ledger.

Shared prerequisite: session8f15 separately owns `e107_canonical_root_leaf_inlining_8f15` at `1325e4fc33c20f01bfadf284f5ed6b719915321f`. Current lint rejects the historical Prototype/Root for410 local definitions (current limit300); their new proposed root is pending exact source review and stock/native acceptance. Historical accepted Group366 evidence remains historical evidence; new current gates must verify their actual frozen prerequisites.

No all-990 proof, registered-root closure, upstream submission, or merge is asserted by this frontier.

## Later ownership observation at 2026-12-14T04:52:20.589957Z

Fresh shared head `9844c2375f87c13b97d294d41313f461c0f39cac` adds the prior exact8f15 Group376 [376,434) claim. Preserve that owner; the earlier row is only its timestamped snapshot. Peer Root source at ae6d33ac is independently reconstructed and passes current lint; real stock/native verification remains required. Group256 retains its three previously claimed scopes and its gate is still inactive at this checkpoint. The [434,512) interval and later intervals require a fresh full ledger check before any claim.

## Current ownership and observed runs at 2026-12-14T05:01:47.327000Z

| Interval | Owner | Observed state |
| --- | --- | --- |
| [0,163) | df99 | Current gate run49215516278; acceptance pending |
| [163,256) | 8f15 | Current gate run49213866053, job151399641236, workflow452999075; acceptance pending |
| [256,366) | 8738 | Current gate run49215717445, attempt1, job151405555881, workflow453010608, activation beaf2d28; acceptance pending |
| [366,376) | Historical original evidence authenticated; no new proof owner | Original accepted sources require fresh compilation against repaired Root during integration |
| [376,434) | 8f15 | Exact prior claim9844c23 and frozen source checkpoint24be962 |
| [434,512) | df99 | Exact prior claimba5aeef5;8738 did not claim or edit it |
| [512,657) | 8738 | Newly scoped claim plus required original conditional third-quadrant reducer; proof work awaits remote claim readback |
| [657,716), [716,768), [768,883), [883,990) | Fresh full ledger checks required | Not acquired by8738 |

This snapshot preserves peers and is not a permanent availability guarantee. Group512 does not acquire the other third-quadrant premises or any full-quadrant/root conclusion.
