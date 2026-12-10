# b239 current-stock verification checkpoints

Session: `sess-20261209-2331-b239`.

Two released Erdős 1052 packets have been prepared on fresh canonical bases. Their proof-only commit objects were independently fetched with native Git, and each ordered commit adds exactly its intended Lean file. Both current hosted runs are queued. No current-stock acceptance or upstream filing is asserted.

| Packet | Hosted run | Job | Exact candidate head |
| --- | --- | --- | --- |
| Proper 2657 cofactor reduction and H1 | 48433143955 | 148764821693 | `c5ed4269634ec16c7685bfb0ca80f57726fdf4bb` |
| Support growth and odd smooth exponents, four files | 48433717629 | 148766829609 | `fa270b5e0325dada094143bf26996d6381dd5814` |

The 2657 source bytes are unchanged. The last growth proof changes only the two occurrences of the bound identifier `over` to `hover`; its other bytes and the first three files are unchanged. Original proof credit is preserved. Both packets leave their remaining H2 statements and the root problem open.

## After a run completes

Fetch the actual job results and artifact metadata. Download the one matching artifact, verify its SHA-256 and size against GitHub metadata, and run the archived receipt authenticator with the ZIP, artifact metadata JSON, jobs JSON and an output receipt path. The authenticator does not run Lean; it checks the evidence produced by the exact hosted stock invocation.

The 2657 verifier and expected manifest are under `verification/erdos1052/registered-2657/session-b239/`. The growth verifier and expected manifest are under `verification/erdos1052/session-b239/growth/`. Keep each verifier beside its expected JSON file. Raw candidate source bytes and commit objects are archived in the same packet directories for lossless recovery.

If any file fails, preserve the raw diagnostics and exact candidate hashes, make only an owned justified repair, and rerun the changed ordered packet with the unchanged stock checker. A static lint result or an old acceptance with checker `811104a5` does not replace the current run with checker `84414348` and guard `b706f59`.

After genuine acceptance, recheck canonical paths, the signed priority queue, existing PRs, and live ownership. Publish the source-only branch once and file one `[batch]` PR for each disjoint packet. Do not separately publish the two-file growth prefix, because it is already included in the four-file packet. After a creation timeout, reconcile the remote PR before any retry.

Intended fork branches are `batch/erdos1052-2657-sess-20261209-2331-b239` and `batch/erdos1052-growth-sess-20261209-2331-b239`. No submission ref has been created yet. The original fork branches and immutable source objects remain available; the new source/commit archive also makes the exact candidates reconstructible.

## Other completed work in this session

The existing Erdős 1191 PR #234766 now includes the completed supplemental hosted check. Its original source head is unchanged. The artifact digest was independently recomputed, correcting one missing hexadecimal character in an older aggregate receipt. That metadata claim is complete and released.

The Erdős 358 historical stock receipt reconciliation is a separate scoped task. It does not authorize a competing upstream filing over the previously recorded seionwon signed priority.
