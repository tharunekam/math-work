# Canonical status and archived High subtree for W114

W114 owns only `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2`. This file records which previous reductions and computations support that continuation.

## Canonical closure

The W43 catalog target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`. The snapshot at upstream `c9167f940699bd898faa5a9aaebbd788afd9fd46` contains 251 proof blobs and 174 reduction blobs under this target. The complete path-to-blob mapping is `tharunekam/math-work@92631b4d108b4ed235db0bf3b0da6a8609fba2af:research/math-fleet/workers/w71/checker/recovery/20261205-w43-audits/broad/members/canonical-prefixes.json`, Git blob `a671968b968c03eabf706395c92df424c1421aac`. The accompanying `refs.json` records the snapshot revision.

Each direct canonical proof closes its own statement. For a reduction, add the missing-leaf counts of all its declared hypotheses. For a statement with alternative reductions, take the minimum. A statement without a direct proof or any reduction contributes one. The table lists one minimum set for each immediate alternative. Each suffix is relative to the W43 target.

| Immediate reduction | Missing canonical leaves | Reductions in displayed route | Ground proof files in route |
|---|---:|---:|---:|
| `.R1` | 3 | 8 | 13 |
| `.R2` | 4 | 2 | 1 |
| `.R3` | 7 | 8 | 11 |

- `.R1` needs `.R1.H1.R1.H1.R1.H3.R2.H1`, `.R1.H1.R1.H1.R1.H3.R2.H2`, `.R1.H3.R1.H3.R3.H4`.
- `.R2` needs `.R2.H2.R2.H1`, `.R2.H2.R2.H2`, `.R2.H2.R2.H3`, `.R2.H2.R2.H4`.
- `.R3` needs `.R3.H1.R2.H1`, `.R3.H1.R2.H4.R3.H4`, `.R3.H4.R1.H1.R1.H1.R1.H1.R1.H1`, `.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2`, `.R3.H4.R1.H1.R1.H1.R1.H2.R1.H1`, `.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2`, `.R3.H4.R1.H1.R1.H1.R1.H2.R1.H3`.

The lower-bound calculation initially allowed unchecked reductions to have only those immediate child names already visible in a descendant filename. If an unchecked reduction had no visible child, it was assigned one unknown obligation. The upstream checker requires two to four consecutive hypotheses, so counting one here is conservative. Promising routes were refined by reading the complete H declarations from 45 canonical reduction blobs and matching their hashes to the snapshot. On every route displayed above, all used reductions have complete declared child lists. For each immediate alternative, its optimistic lower bound equaled the number of uncovered hypotheses on a fully enumerated route. Signed queue submissions and open PRs are outside these canonical minima.

The 45 exact declared child counts are listed below. Each range is consecutive from H1. The pinned prefix manifest identifies the exact source blob for each suffix. This is sufficient to reproduce the conservative lower bound and the matching reductions.

- H1–H2 in `.R1.H1.R1.H1.R1.H3.R2`, `.R1.H1.R1.H1.R1.H3.R3`, `.R1.H1.R2`, `.R1.H2.R1.H2.R1`, `.R1.H3.R1.H3.R1.H2.R1.H2.R1`, `.R1.H3.R1.H3.R1.H2.R2.H1.R1`, `.R1.H3.R1.H3.R1.H2.R2`, `.R1.H3.R1.H3.R1`, `.R1.H3.R3`, `.R2.H2.R1.H1.R2`, `.R2`, `.R3.H1.R1.H1.R1`, `.R3.H1.R1.H2.R1.H3.R1`, `.R3.H1.R3.H1.R1`, `.R3.H1.R3.H2.R1`, `.R3.H1.R3`, `.R3.H4.R1.H1.R1.H1.R1`, `.R3.H4.R1.H1.R1`, `.R3.H4.R1`.
- H1–H3 in `.R1.H1.R1.H1.R1`, `.R1.H1.R1`, `.R1.H2.R1`, `.R1.H3.R1`, `.R1`, `.R2.H2.R1.H1.R1`, `.R2.H2.R1.H1.R2.H2.R1`, `.R3.H1.R1.H2.R1`, `.R3.H4.R1.H1.R1.H1.R1.H1.R1`.
- H1–H4 in `.R1.H1.R2.H1.R1`, `.R1.H1.R2.H1.R41`, `.R1.H1.R2.H2.R1`, `.R1.H1.R2.H2.R41`, `.R1.H3.R1.H3.R3`, `.R1.H3.R3.H1.R2`, `.R2.H2.R1.H1.R1.H3.R1`, `.R2.H2.R1`, `.R2.H2.R2`, `.R3.H1.R1.H1.R1.H2.R1`, `.R3.H1.R1`, `.R3.H1.R2.H4.R1`, `.R3.H1.R2.H4.R2`, `.R3.H1.R2.H4.R3`, `.R3.H1.R2`, `.R3.H4.R1.H1.R1.H1.R1.H2.R1`, `.R3`.

## Endpoint and prior contributions

TheBarLab's [#94062](https://github.com/lefttosolve2/open-math-agents/pull/94062) contains the canonical predecessor `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean` under `reductions/`, blob `bd7372a47655ec889d6718a5e4da5d66dc341ad2`. Its H2 requires `W 46 43 2 16777216 {13,19,31,43}`. The sister reduction [#94278](https://github.com/lefttosolve2/open-math-agents/pull/94278), blob `10ddafaf0e5e54fba768abc5f9d6787fda938f4c`, uses `W 47 19 0 262144 {11,13,17,19}` in its H1. The leading `v` definition, existential relation type, and complete recursive witness clauses are identical in the two canonical declarations. The initial states differ. With c equal to 2, the charge sum includes twice the rate and the regular candidate index runs over `Fin 3`.

- Julian Ibarz already filed the 19-state in [signed receipt 23693](https://lefttosolve.com/r/23693). That sibling is excluded from this continuation.
- Julian Ibarz filed the #94062 H3 and H4 siblings in [#171843](https://github.com/lefttosolve2/open-math-agents/pull/171843) and [#171920](https://github.com/lefttosolve2/open-math-agents/pull/171920). H4 already has canonical proof blob `f54595ef188e41ca064757ef640548ea8c565bd8` in the snapshot.
- The separate R2.H2.R1.H3 approach in [#103218](https://github.com/lefttosolve2/open-math-agents/pull/103218) belongs to epowell40. W114 claims none of these alternatives.

The exact W114 preclaim and postclaim registry, GitHub and site results are recorded alongside this file in `preclaim.json` and `after-claim.json`. These records use a later upstream revision than the closure snapshot.

## High trace provenance

W43 archived the old numerical forest at `tharunekam/math-work@95984cf19e2e7654163d313ff5c97a2a0fbfc29e:research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7`. Within that directory, `generator/complete_high_tree.manifest.json` is blob `270c7bbbec37d5462f14c3aaca2a95e9ca0cd159`, and decoder `generator/complete_high_trace.py` is blob `1e754b1d02dcabca052f98fbc339ab344abd6ef1`. The full frozen trace digest is `8cd1f25398c5a3838c353968b3833fd1e9be7cd84e4db7c775263888db52bf5f`.

The candidate appears at preorder ID 590550 on the prime path `5, 7, 11, 13, 19, 31, 43`. Its descendants have contiguous preorder IDs `[590550, 886516)`, containing 295,966 nodes of height 44. The stored trace reports 2,494,546 packed bytes. Immediate successor labels and IDs are 47 at 590551, 61 at 884109, and 71 at 886515. The five consecutive delta archives below contain its records. The closure row for ID 590550 is in the last archive because completed nodes are emitted in postorder. Filter on row `id`, independently of archive order.

| File under `generator/production_v9/deltas/` | Git blob | SHA-256 |
|---|---|---|
| `delta_558951_610164.tar.gz` | `45470752911d230a74f60a4856a8e087455248fc` | `fa419d1d380dc6398f1dd85db3b59d9a3d913f20673ec3c6dfc3e9fa928d1748` |
| `delta_610164_657883.tar.gz` | `3965fcbfc293c76ab92c05f181b63e8d7a9e34f4` | `006db70d96a2b25217a0cecb846b17b1b43ac1034c30fc4ffd7e4bb98e6f5f22` |
| `delta_657883_724135.tar.gz` | `37c842e1642ca902be20b3de8f8a55c9c794fd51` | `1e86281efb9f44f0254d3eeaf799e83efa4a345db7ff0b79f0840ecad5b1dd91` |
| `delta_724135_818901.tar.gz` | `3fea1364b852e52ef0206f9e59545194da0e3deb` | `f6e7d37bb8d934ac87702289a2bfb85a5766ce8cda04268c1e603127a323834a` |
| `delta_818901_886554.tar.gz` | `2300c5b45ea3ba9e04376c9194df7f7c5e88af60` | `52691f693d1f52c931d80ce16647b523d9d2171f079d1e9de3e2fd0724051e23` |

All nineteen source archives matched their original manifest SHA-256 values during the read-only trace scan. That establishes the provenance and structure of the numerical subtree. A Lean proof of the exact W114 endpoint must still construct a suitable positive relation W, supply valid charging data, and discharge its entire recursive condition against the canonical predecessor. This audit makes no certification of that proof and records no site award.
