# Soft coordinate repair: exact dimension-five scope

The previous hard-coordinate 51-edge stall is not a stall under one-coordinate replacement allowing horizontal deletions. With direction-first bit encoding its mask is 0x4fba6d76fbb1659fceba. In axis 2 the best hard covered crossing count is 10, while the best soft net count is 11 (one deletion). The mask 0x4fba6d76fbb5659eceba is square-free, has 51 edges, and meets every square.

However the stronger assertion that soft moves always strictly improve the lexicographic score (edge count, negative number of empty squares) fails. A new mask 0xd6bc6e7a9bd7f59b9b79 has 52 edges and exactly one empty square, rooted at 0 in directions 3,4. For each axis all 65536 crossing assignments were enumerated. For each assignment, the optimal possible edge count is fixed horizontal count plus crossing count minus the number of conflicting horizontal pairs. Distinct conflicting pairs consist of disjoint horizontal edge copies, so each requires precisely one deletion. All choices of a minimal deletion at each conflict are enumerated for assignments achieving the maximum. Extra deletions strictly lower edge count, so cannot hide a lexicographically improving move.

| Axis | Maximum net crossings | Maximizing crossing assignments | Minimal deletion choices total | Minimum empty squares |
|---|---:|---:|---:|---:|
| 0 | 10 | 15 | 28 | 1 |
| 1 | 11 | 9 | 16 | 1 |
| 2 | 11 | 1 | 1 | 1 |
| 3 | 10 | 3 | 4 | 1 |
| 4 | 10 | 1 | 1 | 1 |

All axis maxima preserve exactly 52 total edges. The Python replay independently checks actual square masks and sizes of every optimal resulting graph, and verifies the earlier 51-edge repair. The 52-edge example was found by a seeded search but the certificate is independent of search or optimizer. It is not globally extremal in Q5 (maximum 56); it does not rule out neutral steps, joint block surgery, or the weighted-sweep target for near-extremizers.

Local exact replay passed 2026-12-05. Remote branch-triggered replay is required before recording CI acceptance.

## Neutral move resolves the new local stall

The 52-edge stall above is not an obstruction to neutral moves. Two explicit soft steps cover every square without reducing edge count:

| Axis | Result mask | Edges | Empty squares |
|---|---|---:|---:|
| 0 | 0xd6bc6e7a9b97f59b5bf9 | 52 | 1 |
| 3 | 0xd6bc697e9b97f59b5bf9 | 52 | 0 |

The first step adds edges (14,0),(28,0), deletes (30,0),(10,2), where an edge is encoded by its lower endpoint and direction. The second adds (2,3),(16,3) and deletes (17,3),(18,3). These are square-free by direct enumeration of all 80 faces. The first includes a single horizontal deletion. The second is an ordinary coordinate replacement. A neutral soft step can therefore make genuine coverage progress possible at unchanged total count, even when strict soft descent is impossible. This proves a concrete escape witness, not a general neutral-path theorem. The updated replay independently verifies these two steps.

The four previous remote runs were still queued on readback; see receipts/20261205T1016Z-pending.json. The updated source also triggers a fresh replay. No new Lean certificate is claimed until its actual pinned job completes and is audited.
