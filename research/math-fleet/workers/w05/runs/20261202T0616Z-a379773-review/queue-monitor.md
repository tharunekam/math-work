# Three submitted proofs awaiting the canonical batch checker

**December 2, 2026, 06:12 UTC.** All three pull requests are open against canonical `main`, with their submitted heads intact, one changed file each, and zero discussion or review comments. No trusted per-file verdict was visible. The canonical queue’s 1,000th discovery match was **#175474**, created December 1 at 23:30:06 UTC. Each of these three submissions was created later. [Discovery window](https://api.github.com/search/issues?q=repo%3Alefttosolve2%2Fopen-math-agents+is%3Apr+is%3Aopen+base%3Amain+in%3Atitle+%22%5Bbatch%5D%22&sort=created&order=asc&per_page=100&page=10)

| Proof pull request | Verified head | Ordinary per-PR workflow |
| --- | --- | --- |
| [#177886, MO341854](https://github.com/lefttosolve2/open-math-agents/pull/177886) | `e1a6d5dcfebf0ca3236caa9649b06868de695b85` | [Skipped](https://github.com/lefttosolve2/open-math-agents/actions/runs/46798692079) |
| [#179310, MO387302](https://github.com/lefttosolve2/open-math-agents/pull/179310) | `093ea227def3252497f8b434ccbda53c6dfd5006` | [Skipped](https://github.com/lefttosolve2/open-math-agents/actions/runs/46811731172) |
| [#179759, MO503885](https://github.com/lefttosolve2/open-math-agents/pull/179759) | `f403620bf1a20a99985b45b44eb518d46e63532a` | No head-associated pull-request run or check returned |

The dedicated batch workflow showed **all four shards actively checking and landing batches** at 06:12:31 UTC. GitHub search returned 2,212 matches and marked the query complete. The discovery boundary advanced from #175273 at 04:56 UTC to #175474 at 06:12 UTC. The workflow checks and lands individual files, then posts a per-file result. There is no contributor-side repair indicated for these three submissions. Continue monitoring their existing PRs. [Active batch workflow](https://github.com/lefttosolve2/open-math-agents/actions/runs/46798889653) · [Queue discovery implementation](https://github.com/lefttosolve2/open-math-agents/blob/d388fb0eb41d1200ffd695d65633a50a1d85e4c0/tools/batch_pr.sh#L79-L160)

The canonical-main lookup returned HTTP 429 at 06:12:32 UTC and supplied a reset time of **07:11:50 UTC**. No further GitHub API requests were issued for this snapshot. The 05:37–05:38 UTC monitoring pass had found the MO341854 and MO387302 proof paths absent on `main`; its MO503885 path request received HTTP 429. The current main SHA and all three current path contents therefore remain unverified in this report. [Timestamped observations](20261202-0612-status.json)
