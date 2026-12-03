# An 8,192-lane check of the 118-case propagation batch

The Lean kernel checked the widened matrix equality in **7.43 seconds**. This one declaration covers 64 copies of the same 128-lane batch. It checks the exact surviving-lane mask, all forced red and blue masks on 218 points, and the six-sweep termination result. It used only `propext`. The complete process took 9.968 seconds, reached 3,112,964 KiB peak RSS and exited zero. The only warning was `linter.defProp`.

| Measurement | Original 128 lanes | Widened 8,192 lanes |
|---|---:|---:|
| Closed proposition, kernel profile | 1.47 s | 7.43 s |
| Native packed evaluation, median | 0.007206 s | 0.352774 s |
| Peak Lean process RSS | 801,268 KiB | 3,112,964 KiB |
| Surviving lanes | 78 | 4,992 |
| Contradictory lanes | 50 | 3,200 |
| Sweeps | 6 | 6 |

For point q, original lane j is copied into positions `8192*q + 128*g + j` for g from 0 through 63. Six shift-and-OR doublings replicate the 128-bit block. A balanced eight-level recursive packing tree combines 218 point blocks; the remaining 38 high blocks are zero. Widening operates separately on the two inputs and the three expected output fields. The alive mask has only one point block. Native verification checked every byte of the four widened board fields against concatenation of the original 16-byte point block 64 times. It then checked the complete output against independent enumeration of 11,772 red triples and 1,590 blue rows on all 8,192 lanes. The source embeds the five original, narrow hexadecimal literals. Its total size is 32,613 bytes.

The wide declaration includes the cost of constructing the widened inputs and expected outputs. It imports only `Init.Data.Nat.Bitwise.Basic`. The 128-lane diagnostic also imported Lean's decision tactic module explicitly. Declaration-level profiling separates the main computation from import time for this comparison.

On this repeated fixture, useful lane throughput rose by a factor of 12.66. At 8,192 lanes per 7.43 seconds, the mathematical candidate would have capacity for about 1.98 million lane updates in 1,800 seconds **if every batch were full, took six sweeps, matched this fixture's cost and consumed the entire time budget**. A complete binary search using one lane per node would then allow roughly 0.99 million splits in total, or about 1,073 splits per original residual. The two observed adaptive samples needed 737 and 10,786 splits. Other residuals, heterogeneous batch contents, batch linkage, additional soundness reductions and the full import graph remain unmeasured. The 8,192-wide process came within 32,764 KiB of its 3-GiB RSS guard. The run supports amortizing word operations across lanes; it establishes neither the total board time nor the capacity for a 32,768-lane job.

Regenerate the source and native receipt with `python3 -B build_wide.py` alongside the original `bitparallel-v1` directory. In the same worker runtime, use the shared read-only lock and `python3 -B run_wide.py` in a fresh output directory to reproduce the kernel measurement. The runner preserves any previous `kernel/` output. The compiler's exact input, guard, timings and output hashes are recorded in `kernel/run.json`.
