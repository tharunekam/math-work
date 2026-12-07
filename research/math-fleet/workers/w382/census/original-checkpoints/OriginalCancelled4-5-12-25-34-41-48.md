# Seven additional original 21-point kernel cancellations

At 15:35 UTC on December 7 the original 96-part run had 35 cancelled parts, 25 running parts and 36 queued. The shared setup had succeeded. Each of the seven newly cancelled parts downloaded the accepted base, stopped during its finite decision, and skipped both certificate uploads. [Previous 28-part inventory](https://github.com/tharunekam/math-work/commit/f9f90562483799586b70cfb93c129e87582af165)

| Part | Completed UTC | Original key interval | Eligible words | Front nodes | Source portions |
|---:|---|---|---:|---:|---:|
| [4](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888249) | 2026-12-07T14:44:14Z | [220, 238) | 89,624 | 3,787,197 | 7 |
| [5](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888513) | 2026-12-07T15:27:30Z | [238, 331) | 57,519 | 5,092,038 | 10 |
| [12](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888219) | 2026-12-07T15:30:43Z | [475, 563) | 78,100 | 3,561,661 | 6 |
| [25](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888265) | 2026-12-07T15:14:11Z | [934, 949) | 78,873 | 2,451,330 | 6 |
| [34](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888184) | 2026-12-07T14:43:09Z | [1335, 1380) | 89,784 | 3,116,913 | 6 |
| [41](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888321) | 2026-12-07T15:15:58Z | [1594, 1640) | 90,407 | 3,451,824 | 8 |
| [48](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888251) | 2026-12-07T15:19:50Z | [1820, 1837) | 91,632 | 2,902,495 | 7 |

The 50 disjoint portions in this inventory cover 575,939 eligible words and 24,363,458 original front nodes. Thirteen individual keys exceed the per-portion threshold and use the existing declaration-level splitter. The companion verifier checks continuity and coverage against the pinned original manifest and independent 4,096-key table. Execution remains with the existing protected owner and its original or alternative checker jobs. The separately archived capacity proof covers the full underlying 21-point mathematical case. [Independent full computational proof](https://github.com/tharunekam/math-work/blob/82c546884732e40d141f4fbc74ab32a32581d081/research/math-fleet/workers/w382/finset-package/opposite-tail-split/Population21.md)
