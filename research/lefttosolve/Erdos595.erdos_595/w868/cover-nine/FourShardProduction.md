# Four-worker production replay for the finite positive certificate

**Status: prepared; production has not been launched or verified at this checkpoint.** This campaign quantifies over the 14,664 frozen nine-vertex table indices. It does not by itself prove catalogue completeness, the 29-edge graph result, or the original infinite Erdős 595 claim.

The exact pinned timing jobs at `779b6fadeaa4b54f8219363f0d9354e6c631ac8a` verified the isolated 748-entry pivot at index 879 in 225.87 seconds and the complete 32-index range [13184,13216) in 300.65 seconds. Their peak child RSS values were 628 MiB and 795 MiB. At the second measured rate, the old two producers would each need approximately 5.3 hours for numerical work alone, close to the hosted limit even before the range joins and delivery of objects.

| Producer | Half-open interval | Frozen numerical batches | Four-lane estimate | 50% slower, plus 30 minutes |
|---|---|---:|---:|---:|
| q0 | [0, 3137) | 154 | 2.67 h | 4.50 h |
| q1 | [3137, 6875) | 146 | 2.66 h | 4.48 h |
| q2 | [6875, 10776) | 138 | 2.67 h | 4.51 h |
| q3 | [10776, 14664) | 135 | 2.67 h | 4.50 h |

All 573 numerical batches remain the original, contiguous batches, with unchanged proof terms and at most 32 cores each. No second complete two-shard numerical campaign runs alongside this one. The four quarters are independent units of persistence; q2 follows q0 and q3 follows q1 to retain the previous ceiling of two paid hosted workers and four compiler processes per worker. These are throughput scenarios, not guaranteed bounds. The compiler step gets 310 minutes inside a 345-minute job. On failure, the workflow preserves the available ordinary sources, public objects, per-file compiler results and their hashes to support diagnosis before repeating work.

Each completed producer exports its bundle SHA-256 and run attempt as GitHub Actions job outputs, separately from the bundle that the final worker downloads. The final worker requires the same repository, run ID, source commit, compiler and source policy across quarters. It verifies every packaged receipt, source and output hash; shared objects must match. The same-run attempt parameter permits reuse of successful earlier attempts when rerunning failed jobs only. Two new ordinary modules join q0/q1 and q2/q3, then the unchanged production proof generator joins those halves at 6,875. A final ordinary import checks the exact type of `W868.NineMasks.all_cores`. The separate finite graph and infinite results do not follow from this numerical theorem alone.

The workflow template is inactive outside `.github/workflows/`. Activate that exact file once the real [64,66) public-object cross-worker join in run 47775900383 has passed and a fresh run-state check excludes duplicates. The workflow rechecks the original two timing jobs and all three canary jobs through the Actions API before admitting any production compilation. The public-only mode is conditional on this successful transfer; no fallback silently substitutes different objects.
