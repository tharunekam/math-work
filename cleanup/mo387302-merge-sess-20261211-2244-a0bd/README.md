# MO 387302 canonical merge reconciliation

Session: `sess-20261211-2244-a0bd`.

The existing full disproof in [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) was merged by the upstream batch checker at `2026-12-12T00:43:45Z`, canonical commit `80d86a72ead58c4154d0ac5008ccf26ae0179918`. The upstream batch report records one merged file and kernel acceptance within `propext`, `Classical.choice`, and `Quot.sound`.

`proofs/mo-387302.lean` at that merge is exactly 79,798 bytes, Git blob `b484307e75f0333c0fa455b5521ba1c58a18b105`, SHA-256 `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13`. These match the original submitted source at `093ea227def3252497f8b434ccbda53c6dfd5006`. The merge is an ancestor of the observed current upstream main `1ac12c8a6b5486bcfe974096aad9e5eabe5a9e57`; the intervening complete seven-file diff does not change this proof.

The original mathematical proof, formalization, independent review and checker receipts remain credited to worker `w02` and its recorded contributors. This session performs source and registry reconciliation only. It does not rerun Lean, modify the proof, create a new filing, or assert a separately observed leaderboard position.

`acceptance-evidence.json` contains the primary PR metadata, exact changed-file list, upstream batch result, raw immutable source HTTP/hash observation and merge reachability evidence. The current registry claim is narrow: mark the exact existing submission complete, retain every original proof field and author, and close the stale follow-through blocker. No proof branches will be deleted.
