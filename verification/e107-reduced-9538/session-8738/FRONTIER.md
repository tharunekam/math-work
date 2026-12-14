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
