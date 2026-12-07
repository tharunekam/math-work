# Original parts 9, 19, 20 and 50

At 14:31 UTC the original 96-part run had 28 cancelled kernel jobs, 30 running parts and 38 queued. The four newly cancelled jobs each downloaded the accepted shared base. Each stopped while compiling the finite decision and skipped both certificate uploads. The previous 24 are recorded at [99bbd4c6](https://github.com/tharunekam/math-work/commit/99bbd4c6b5a33c0df6fe5b3aa6561eaf5712e918).

| Part | Job completed UTC | Original key interval | Eligible words | Front nodes | Source portions |
|---:|---|---|---:|---:|---:|
| [9](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888175) | 2026-12-07T14:28:02Z | [412, 439) | 77,357 | 4,263,444 | 8 |
| [19](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888116) | 2026-12-07T14:14:05Z | [789, 823) | 74,031 | 4,100,776 | 9 |
| [20](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888257) | 2026-12-07T14:27:31Z | [823, 856) | 81,213 | 3,396,612 | 7 |
| [50](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888061) | 2026-12-07T14:29:05Z | [1846, 1850) | 94,803 | 1,839,319 | 4 |

The 28 disjoint portions cover 327,404 eligible words and 13,600,151 front nodes. 8 individual keys exceed the per-portion word or node threshold and use the existing declaration-level splitter. The companion verifier checks every proposed interval against the pinned source manifest and the independently tabulated per-key counts. A successful kernel audit with its artifact establishes proof coverage.
