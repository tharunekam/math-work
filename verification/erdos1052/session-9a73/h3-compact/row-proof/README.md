# Row841 compact-frontier proof preparation

Session: `sess-20261214-0600-9a73`. This directory records partial work on the unchanged original sixHoles row32, base10321, packet841. **The whole row and registered H3 are not proved by this checkpoint.**

`Checkpoints.lean` records121 compact paths. Every segment candidate proves an exact full-cursor transition using the previously verified `Frontier` bridge; no path alone certifies that an earlier sibling was processed. The final chain must cover3837 original actions, including four zero opcodes after the explicit packed instruction digits end.

`pilot-000/` has strict compilation, separate native-kernel replay, exact-type checks, and standard-only named axiom reports. Its first audit replay failed only because the audit directory was missing from the module search path; both the failure and successful corrected replay are preserved. `pilot-060/` records successful strict source compilation followed by an external SIGKILL of native replay, with the cause unknown. That segment is not accepted at this checkpoint. Other generated segments and the unconditional final assembly remain proof candidates.

`final-checks/` contains successful scalar source/native receipts and source-checked conditional endpoint bridges, plus the earlier failed endpoint diagnostic. These are preparation for the final unparameterized theorem, not a proof of that theorem. Exact commands, source hashes, raw streams, measured resource data and qualifications are retained. The proof driver keeps one thread,300seconds per command, and3500MiB measured peak-RSS acceptance; it does not claim a hard OS RSS limit.

All original sources, mode, certificate, root state, depth, configurations, numeric guards and target statements remain unchanged. No stock upstream verdict or leaderboard credit is asserted. See `CHECKPOINT-01.json` for the immutable status at the first partial milestone.
