# Marked configuration cases for the bounded graph certificate

The two exceptional vertices are the ordered marks 0 and 1. A pattern is present when its numbered vertices have an injective realization respecting both marks and all listed edges. Additional edges in the host are allowed. At distance 2, split first on pattern 3488, then on 7147 when 3488 is absent. At distances 3, 4 and 5 the respective patterns are 14727, 18928 and 15892. The remaining distances retain their original root.

Each positive case starts at its present pattern. A negative case starts at the original root or the next present pattern. A call to an excluded pattern contradicts its absence. Thus the only Boolean checks needed are the reachable active rows. The proof of this last implication is in `conditional/ConditionalRows.lean`, currently awaiting a pinned kernel replay.

| Distance | Active rows in successive cases | Original rows |
| --- | --- | --- |
| 2 | 3489, 3659, 6943 | 14091 |
| 3 | 5884, 8851 | 14735 |
| 4 | 9186, 9751 | 18937 |
| 5 | 7640, 8260 | 15900 |
| 6 | 5142 | 5142 |
| 7 | 1425 | 1425 |
| 8 | 653 | 653 |
| 9 | 251 | 251 |

The row identity is its original, zero-based index. The regions are pairwise disjoint within each distance and exhaust all 71,134 original rows. The largest region has 9,751 rows. At distance 2 the two negative cases have 2 and 83 calls crossing a boundary. The negative case at each of distances 3, 4 and 5 has exactly one such call.

Run `node search/partition_distance_forks.mjs` from the worker directory and compare stdout byte-for-byte with `checker/marked-distance-partitions.json`. Every source is authenticated by its compressed Git blob. A region digest is SHA-256 of the increasing decimal original row indices separated by LF with a final LF. This is an independent decomposition of the existing exact certificate. The seven-file upstream candidate continues through its original official checker.
