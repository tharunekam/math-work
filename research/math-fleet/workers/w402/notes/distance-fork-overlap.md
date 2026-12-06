# First geometric splits in the distance certificates

The original distance certificates have 71,134 rows. Follow the only remaining child whenever every other extension already has a local certificate. The first row with two surviving children gives a geometric division by the extra neighbor chosen at its pivot. A child may reuse rows through an embedding. The following counts include all such dependencies.

| Mark distance | Named vertices at split | Original rows | First child | Second child | Shared rows |
|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 14091 | 3489 | 14087 | 3489 |
| 3 | 6 | 14735 | 3562 | 14732 | 3562 |
| 4 | 9 | 18937 | 4574 | 14358 | 0 |
| 5 | 10 | 15900 | 4542 | 11353 | 0 |
| 6 | 10 | 5142 | 2086 | 5138 | 2086 |
| 7 | 12 | 1425 | 828 | 1420 | 828 |
| 8 | 13 | 653 | 256 | 648 | 256 |
| 9 | 14 | 251 | 118 | 246 | 118 |

The distance-four and distance-five children have disjoint dependency sets. If the canonical file runtime requires a finer mathematical split, those two divisions preserve all original witnesses and provide independent subproblems. At the other six distances the second child already uses every row of the first one. Splitting there would leave nearly the whole computation in one file.

The audit pins each compressed certificate by Git blob, traverses both ordinal and relabeled-embedding edges, and verifies that the two child closures together with the initial chain account for the entire original certificate. The root edge lists, pivot labels and child identifiers are in `checker/first-nontrivial-forks.json`. Reproduce the counts with `python3 search/audit_first_forks.py .` from this worker directory.
