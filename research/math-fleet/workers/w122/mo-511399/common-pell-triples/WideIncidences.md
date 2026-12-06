# Coefficient incidences through 1,024 heights

For $1\le a\le8$ and $a<b<c\le65536$, the exact squarefree-kernel search recorded 14,418,721 positive incidences across $1\le x\le1024$. A Bloom filter records the first encounter. A later positive lookup increments an exact candidate set, and the next lookup promotes the coefficient triple. Every triple appearing at least three times is promoted. An independent integer-square-root pass through every height for each of the 924 promoted triples retained all 909 triples with at least three true incidences. A small control agreed with the direct kernel incidence implementation on 431,388 positive results and 90 strong triples.

Primitive normalization, a further scan through $x=262144$, and the integral regular input gave 789 distinct curves. Of these, 714 had three recorded marks, 71 had four and four had five. The four five-input curves were $(1,2,53),(1,10,1407),(1,24,97),(5,24,3749)$. [Source](coefficient-incidences-wide.mjs) [Complete bounded results](wide-1024-results.json)

For $1\le a\le24$ and $a<b<c\le1000000$, the prescribed-pair scan combined each $u\in\{1,2,3,4,5,8,11,15\}$ with each $v\in\{16,18,19,22,23,25,26,27,28,30,31,32\}$. All 96 pairs were tested. Of 274,059 fingerprint collisions, 5,517 passed both exact square tests, giving 5,427 primitive models. Scanning through $x=5000$ used 27,573,966 noncontrol tests. After integral chord, half-coordinate and torsion operations, 5,115 models had two recorded inputs, 295 had three, 14 had four and three had five. [Million-coefficient results](million-mixed-results.json)

The sparse height search was also repeated separately for leading coefficients $2$ through $8$, final coefficient through $50,000$, squarefree classes through 16 and square parts through 64. It keeps precisely the heights $(d s^2-1)/a$ that are positive integers. [Seven sparse height rectangles](sparse-additional-seven.json)

Five more unrestricted simultaneous Pell calculations completed.

| Primitive coefficients | Every positive integral input | Surviving classes |
| --- | --- | --- |
| 1, 14, 11999 | 1, 6, 856, 10081 | 8 |
| 3, 22, 2533 | 38, 84, 560, 7509 | 8 |
| 4, 33, 2929 | 3, 56, 451, 1980 | 8 |
| 2, 15, 171197 | 2, 19, 24, 5706 | 16 |
| 8, 35, 770883 | 1, 28, 118, 2753 | 8 |

[Complete curve results](five-wide-complete.json) [Verifier](verify-wide-curves.mjs)
