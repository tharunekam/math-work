# Nine disjoint blocks in 138-block direction packings

Each of the two tables on 66 directions has 138 six-blocks, covers 2,070 of 2,145 pairs exactly once, and contains nine mutually disjoint blocks. Under any relabeling, neither table embeds into any of the three catalogue designs. Every missing block of a full design would have to be a six-clique in the 75 unused pairs. Neither leave contains even one six-clique, so improving either construction requires replacing an existing block.

The two tables each retain 137 rows of catalogue design 2 or 3, respectively, and introduce a new block disjoint from eight chosen retained rows. The archive gives 1-based input row indices, all 138 rows, and nine explicit disjoint rows for each table. These are direction-only constructions. The 13-point signed section examples are in the distinct paired 133-block and eight-endpoint rooted packets.

## Exhaustion on each complete catalogue design

| Catalogue design | Disjoint seven-block families | Disjoint eight-block families | Disjoint nine-block families | Maximum |
|---|---:|---:|---:|---:|
| 1 | 7,735 | 0 | 0 | 7 |
| 2 | 8,710 | 286 | 0 | 8 |
| 3 | 9,958 | 234 | 0 | 8 |

Run `node verify.mjs` in this directory. The verifier first validates the three complete designs, then recursively visits every disjoint family in increasing row order, without using automorphisms. It independently reconstructs both packings, verifies every direction pair and disjointness certificate, and enumerates every six-clique in the leave. The obstruction applies to these three named catalogue designs. The full 143-block positive-gluing construction remains open.
