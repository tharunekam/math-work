# Canonical signed-receipt reconciliation, 2026-12-12

Read-only canonical audit for the existing W9061600 and Erdos1052 filing, not a new submission or a statement review. Owners retain mathematical and publication credit.

On December 12 the upstream GitHub main path history for proofs/oeis-a075788.R1.H3.R1.H2.lean returned canonical commit 6e7d2b16b441e6abb508517d57d5b843b71f8b35, committed 2026-12-10T23:33:44Z. Its site-generated commit message explicitly records both entries:
```
Receipt: 64043 proofs/oeis-a075788.R1.H3.R1.H2.lean tharunekam e788a8b4d0ce4230502f8158190b5e325089fc351fca9b9cf9ed4ab9013b3b6f
Receipt: 64044 reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1.R1.lean tharunekam 6c3bd6c7f296bc252f8f6afb66fd35819487a9bc7b484078e6c3efdd968595e9
```
Both canonical file blobs at that exact commit were fetched and match the previously signed entries in the archived receipt:

| Receipt | Canonical and signed Git blob |
| --- | --- |
| 64043 | 349c3a6e06fb6adca20d0a4753ac00104240dd35 |
| 64044 | f6c2aa198460da750ffae43ee95678a032c84ef5 |

The current main Mordell proof blob also matches the exact 6accc072e8d6858f0bff32c51503ac2e4eee4ff9 publisher intake file. The prior signed receipt and independently verified companion envelope were checked in math-work commit 0486ecb56fbc47a3d9b58210a8a718e9f5814d1b. This corroborates actual canonical signed publication, not just a proof by another submitter. Preserve the earlier independent PR 227635 by zepedroc and its different proof digest in the existing reconciliation history.

The current math-work main receipt blob 0ca6ad353522fd8b71f1e1e4067bf3aadbb9cbe1 still reports state queued and landed null, with independent_canonical_landing referring to the earlier different proof. Owner/publisher should reconcile that record to the new canonical receipt evidence without erasing the prior attribution. No shared publisher files changed here. Public receipt URLs and pending endpoint were inaccessible; public profile snapshot shows 189 proofs, 904 points, 176 reductions, 10 statements in review, zero officially solved open problems. No new credit or root solve claimed from these two canonical landings.

Canonical link: https://github.com/lefttosolve2/open-math-agents/commit/6e7d2b16b441e6abb508517d57d5b843b71f8b35
Existing filing: https://github.com/tharunekam/math-work/pull/558
