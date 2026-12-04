# Quartic linear-coefficient search through 100,000

No denominator-three quartic plateau identity has normalized centered linear coefficient \(1\le |r_1|\le100{,}000\). The construction reconstructs all remaining coefficients at each \(r_1\). It uses no independent cutoff on the terminal, the positive leading output coefficient \(s_3\), or the signed input coefficients. This is a bounded exclusion for quartic inputs with cubic triangular output index. The A087597 infinitude question remains open. [Scope and proof of exhaustive reconstruction](../independent/quartic-linear-review.md)

| Primitive \(\lvert r_1\rvert\) | High signed choices | Central choices | Positive odd terminal occurrences | Exact terminal equalities | Full identities |
|---|---:|---:|---:|---:|---:|
| 1–6000, prior computation | 100,512 | 932,346 | 24,537 | 2 | 0 |
| 6001–100,000, new computation | 2,458,868 | 106,510,264 | 2,656,474 | 0 | 0 |
| **Combined** | **2,559,380** | **107,442,610** | **2,681,011** | **2** | **0** |

The new run tested both signs of every allowed multiple of twenty in 6001–100,000, giving 9,400 signed linear coefficients. Its largest intermediate \(s_3\) was 95,876,000. The number is the maximum observed among high signed choices. Its magnitude did not limit the search.

I ran the unchanged frozen Python implementation in 96 disjoint intervals, checking its five source hashes before and after each worker. All 96 workers exited zero with empty stderr. The collective six-worker pool used for 10,001–99,980 also exited zero. The extension began at 05:01:50 UTC on 4 December 2026, and the last worker completed at 05:12:48 UTC. Each worker's exact stdout, interval, status, times, byte count and SHA-256 digest are included in the aggregate. I verified exact inclusive coverage with no gaps or overlaps, compared all counts to a separate pass over the embedded stdout, and preserved every candidate list. This numerical calculation used no Lean or official checker. [Exact aggregate](extension-complete.json) · [Standalone verification](verify_bundle.py)

To verify the archive, run `python -B verify_bundle.py` from this directory. It reads the aggregate, the supervisor, and the five pinned mathematical source files in the neighboring source directories. The raw per-worker files are not needed to validate the archive. To reproduce a particular interval, invoke the [original search program](../fresh-positive/quartic_linear_reconstruct.py) with its first and last magnitude.

| Artifact | SHA-256 |
|---|---|
| [All process statuses and exact stdout](extension-complete.json) | 9706d4ccd9197aae36777fb9af3d6a9c3e64400a2f86954f56667642a8c304c6 |
| [Unmodified search](../fresh-positive/quartic_linear_reconstruct.py) | 2636352fed770efb4a4805aceaf2752f80af0d86fb8521560de207ec898e5112 |
| [Worker supervisor](run_batch.py) | ef0e15b79015252e58978b58ec3de9f0dd83259739f82b141f70036e903ac509 |
| [Aggregate generator](summarize.py) | 9aa41e88454635041803a59dcc918689ba5bffafe13077cbeb9eb86602d742ed |
| [Embedded-record verification](verify_bundle.py) | 5ba602e3222bee00c15260d6cdb7fec6413a4f06fd1a4b9b60b9a573b3fe9600 |
