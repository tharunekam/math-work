# The 90-site progression-free bound

Every progression-free subset of the 90 consecutive sites has at most 40 elements. The explicit witness in `sharpness-40.json` reaches 40, with 23 sites on the left and 17 on the right. Independent direct verification checks all 1,305 nonconstant length-four arithmetic progressions contained in the interval.

For the upper bound, split at 45 and reflect if necessary to place the larger population on the left. If that population is at most 20, the total is at most 40. The finite search covers every progression-free 21-site and 22-site left half. The rank-23 replay uses the recorded affine certificates. The previously stock-accepted H4 theorem handles all remaining half populations.

| Larger population | Number of fixed halves checked | Maximum permitted opposite population |
|---:|---:|---:|
| 21 | 8,281,508 | 19 |
| 22 | 265,779 | 18 |
| 23 | 2,892 | 17 |
| 24 or more | 2 saturated 24-site masks; H4 also proves the larger population equals 24 | 16 |

For rank 21, `h1-shard.mjs` partitions the seed space into 32 even-majority and 16 odd-majority ranges. All 48 ranges are present in `h1-checked-continuations.json`. Suffix populations 8 through 12 account for 8,002,925 boards and 753,738,480 exact deletion-search nodes. Suffix populations 13 and 14 account for the other 275,020 and 3,563 boards, with their individual earlier certificates in `rank13-h1.json` and `rank14-continuations.json`. The seven population counts sum to the independently enumerated 8,281,508 boards.

Run `python3 -I verify-h1-results.py` in this directory to check the complete shard accounting and the explicit witness. To replay a numerical shard from its inputs, use `node h1-shard.mjs N` with N from 0 through 47. The H2 trace is in `full-h2-continuations.json`. The H3 computation is in the sibling `20261208-w382-h3-kernel/physical-replay` evidence directory.

The stock Lean checker accepted H4. The final H1, H2 and H3 Lean files still need accepted stock receipts. The numerical bound and explicit attaining witness are recorded here with that distinction.
