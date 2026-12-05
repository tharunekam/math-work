# The two-host prefix of sample 227 has no compatible completion

Fix the exact assignments on orbits 0 and 14 in sample-227-two-hosts.json. The table below exhausts the next necessary vector-host conditions in the elementary-abelian 2,187-point model. A signed placement specifies the vector host and its two local orientation signs. These are counts of assignments at nodes of a finite search, not counts of whole incidence geometries.

The first level, orbit 11, has 2,868 possible signed placements under this prefix. The necessary screens reject 2,863. Exactly five third-host assignments remain. For each of those we recomputed the eligible spaces for every outstanding orbit, selected an orbit with the smallest number of placements and checked every placement.

| Third-host choice | Next orbit | Signed placements checked | Placements passing that level |
|---|---|---:|---:|
| 1 | 5 | 2,056 | 3 |
| 2 | 31 | 1,920 | 0 |
| 3 | 24 | 1,844 | 0 |
| 4 | 24 | 1,844 | 0 |
| 5 | 13 | 2,412 | 0 |

The three remaining fourth-host assignments all fail on orbit 30. Their respective counts are 992, 992 and 1,032. Every final case has an explicit triangle forcing at least 28 points. The independent standard-library replay reconstructs the host choices and all 3,016 final contradictions. Earlier screens are a combination of direct hull growth, forced-host incidence and agreement of translated planes. These earlier tests have per-assignment records in the C++ census.

The first-level receipt is sample-227-orbit-11-complete.json. The five rows above are reproduced in order by sample-227-orbit-5-complete.json, sample-227-orbit-11-complete-child-02.json, sample-227-orbit-11-complete-child-03.json, sample-227-third-choice-4-complete.json, and sample-227-third-choice-5-complete.json. SAMPLE-227-THREE-HOSTS.md gives the final branch and its independent receipts. The complete tree contains 2,868 + 10,076 + 3,016 = 15,960 signed placement checks across three levels.

To reconstruct selected children of a completed census, run the bounded driver from the constructions directory.

```sh
python screen-bose-children.py --parent sample-227-orbit-11-complete.json --children 2 3 --out-dir /tmp/w102-replay
```

This excludes the fixed two-host prefix. Alternative choices for orbit 14 above the initial one-host assignment and other admissible base embeddings remain open.
