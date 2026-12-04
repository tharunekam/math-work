# Verification of the quartic range extension

The 96 extension receipts cover the inclusive primitive coefficient magnitudes 6,001 through 100,000 with no gap or repeated magnitude. At the allowed multiples of twenty this amounts to 9,400 signed coefficients. The frozen mathematical program and its four pinned dependencies are byte-identical to the previously reviewed fixed-linear construction. Its exhaustion at a given normalized \(r_1\) allows the terminal, the leading output coefficient \(s_3\), and the remaining coefficients to vary without additional bounds. [Earlier proof and source review](quartic-linear-review.md)

I verified the aggregate against the 96 local raw stdout files and the 96 raw status files. In particular, every embedded stdout string reconstructs the exact UTF-8 bytes of its corresponding file, totaling 97,242 bytes. Each recorded digest, byte count, interval, hit count and pinned source map agrees. The ordered intervals start at 6,001 and advance without a gap through 100,000. Each worker requested both signs, all four primitive shifts, and unrestricted remaining coefficients. The author recorded exit zero and empty stderr for all 96 workers. This audit checked the recorded statuses. I separately reran the two endpoint batches with the unchanged program; they also exited zero with empty stderr.

| Replayed interval | Positive odd terminal choices | Full identities |
|---|---:|---:|
| 6,001–6,200 | 1,651 | 0 |
| 99,981–100,000 | 12,756 | 0 |

Both replays exactly matched the corresponding embedded stdout. I also ran the standalone verifier against the five frozen mathematical sources and the supervisor. It reproduced the aggregate. A separate summation over the 96 original files gave 2,458,868 high signed choices, 106,510,264 central choices and 2,656,474 positive odd terminal occurrences. There were zero exact terminal equations or full identities. The greatest \(s_3\) among the high choices was 95,876,000.

Together with the earlier exhaustive magnitudes 1 through 6,000, this excludes normalized \(1\le\lvert r_1\rvert\le100{,}000\) throughout this quartic-input, cubic-output strict denominator-three plateau shape. It leaves larger primitive magnitudes and the A087597 infinitude problem open. No Lean or official checker ran.

| Reviewed item | SHA-256 |
|---|---|
| [Extension report](../quartic-linear-extension/RESULTS.md) | 2201f94ac0367356eb6e9d02140ca66471d648754e65d49e182ea171905d46fe |
| [Aggregate containing all worker records](../quartic-linear-extension/extension-complete.json) | 9706d4ccd9197aae36777fb9af3d6a9c3e64400a2f86954f56667642a8c304c6 |
| [Worker supervisor](../quartic-linear-extension/run_batch.py) | ef0e15b79015252e58978b58ec3de9f0dd83259739f82b141f70036e903ac509 |
| [Aggregate generator](../quartic-linear-extension/summarize.py) | 9aa41e88454635041803a59dcc918689ba5bffafe13077cbeb9eb86602d742ed |
| [Standalone verifier](../quartic-linear-extension/verify_bundle.py) | 5ba602e3222bee00c15260d6cdb7fec6413a4f06fd1a4b9b60b9a573b3fe9600 |
| [Mathematical reconstruction program](../fresh-positive/quartic_linear_reconstruct.py) | 2636352fed770efb4a4805aceaf2752f80af0d86fb8521560de207ec898e5112 |
