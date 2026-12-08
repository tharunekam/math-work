# Final dispositions of the December 5 signed batches

Seventeen of the original eighteen signed rows landed on canonical upstream. For each of the seventeen, the bytes in its landing commit reproduce both the originally signed Git blob and the signed SHA-256. Sixteen files still had those same bytes at the December 8 main commit `191d534782b98481e1b50a3d2ab8db7ae43a304f`. [Complete record of the 18 source comparisons](dec5-final-dispositions.json) · [December 5 provenance snapshot](../2026-12-05/signed-canonical-provenance.json)

| December 5 signed receipts | Landed | Rejected |
| --- | ---: | ---: |
| 36119–36124 | 6 | 0 |
| 36279–36282 | 4 | 0 |
| 36645–36649 | 4 | 1 |
| 36939–36941 | 3 | 0 |

Receipt 36280 matched the signed Erdős 1052 proof at landing. Its path subsequently changed. The signed service rejected 36649, the A401119 reduction, because a different source already occupied its path on main. The two Erdős 687 contributions are both exact at landing and at the December 8 check. [Third signed batch](https://lefttosolve.com/api/submissions/bccd97847958dd9ee57586ea) · [Erdős 687 landing](https://github.com/lefttosolve2/open-math-agents/commit/9268cced75d4be8c7864b72e493fb796dde1120f)

## The two W22 children held on December 5

The signed W22 parent and first two child proofs landed on December 7 at 09:48:49 UTC. The next two children were signed at 10:23:58 UTC as 59222 and 59223. Both were still queued at the December 8 check. Later that day on December 7, @adammcarter opened two ordinary single-file PRs for those paths. Those PRs merged on December 8 with different proof bytes. The single-PR setting for deferring to earlier signed rows was `off` at both merges. The row-level record gives the authorship, dates, digests and merge commits for comparison. [Parent and first two children](https://github.com/lefttosolve2/open-math-agents/commit/14aa6c8578db4df935597e2ab40ffd789c559cdc) · [Two signed rows](https://lefttosolve.com/api/submissions/a2aee2913b5be12bf795bedf) · [H3 PR](https://github.com/lefttosolve2/open-math-agents/pull/224483) · [H4 PR](https://github.com/lefttosolve2/open-math-agents/pull/224487) · [Official single-PR setting](https://github.com/lefttosolve2/open-math-agents/blob/191d534782b98481e1b50a3d2ab8db7ae43a304f/tools/site_receipt.sh#L1-L23)
