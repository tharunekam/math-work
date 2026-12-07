# Cubic deadlines above the unique depth-fourteen optimizer

Prescribe the first fourteen entries as 0, 1, 4, 26, 38, 83, 126, 300, 393, 546, 769, 1007, 1297, 1566. Write cost for the maximum of a_i / i³ over all one-based positions of a finite row. At cost at most 1 the numbers of valid extensions at depths 14 through 19 are respectively 1, 43, 129, 36, 3 and 0. Cost 1 therefore supports length 18 and fails at length 19 above this particular prefix.

The exact minimum cost at length 19 for this prefix is 5090/4913. The suffix 3313, 3722, 5090, 5665, 7016 attains it, with the binding coordinate at position 17. Enforcing a strict inequality at every coordinate leaves counts 1, 81, 305, 162, 20 and 0. The source checks every possible candidate in each integer interval. It checks the witness separately by comparing all unordered triple sums, including repetitions.

For an increasing B₃ row, the exclusions when appending x are x+a+b=c+d+e and 2x+a=c+d+e with old entries. Cancellation of any shared x reduces to old two-sum or one-sum uniqueness, or an old two-sum equals x+a, already excluded after padding with an old term. Three copies of x exceed every other triple. The one-x exclusion alone already forces zero at depth 19 at cost 1, with frontier widths 1, 43, 146, 71, 6 and 0. This weaker filter gives a small formal certificate. The minimum above is specific to the prescribed prefix. The original liminf problem quantifies over all finite coefficients.

## Exact optima for the next two ranks

| Final rank | Minimum cost | An attaining suffix, in increasing order | Position attaining the maximum |
| --- | --- | --- | --- |
| 19 | 5090/4913 | 3313, 3722, 5090, 5665, 7016 | 17 |
| 20 | 7330/6859 | 2704, 4347, 4979, 6088, 7330, 8483 | 19 |
| 21 | 3568/3087 | 3141, 4501, 5133, 6589, 7921, 8993, 10704 | 21 |

With every coordinate strictly below the indicated price, the exact frontier widths from rank 14 onward are `1,110,591,586,124,7,0` at rank 20 and `1,256,2878,8706,6806,1835,117,0` at rank 21. The zero final widths prove the lower bounds. Direct enumeration of unordered triples in the attaining rows proves the upper bounds. To reproduce, run `python fixed_prefix_frontier.py --rank 20` and `python fixed_prefix_frontier.py --rank 21`. The no-argument and `--book` outputs match the original program byte for byte.

The pinned rank-19 proof and its 18-module closure are recorded at `e9281496f4bd84b623fb9a2a857c124b1476c478`. The rank-20 Lean source is at `b22536df2c85891edb21f3a37ec428810b8b34ef`. The rank-21 frontier above is independently reproducible in Python. All three minima assume the same prescribed fourteen entries. No finite list of these minima settles boundedness across every rank.

The earlier [rank 20–22 study](RootedDepth20To22.md) already reported these optima and witnesses. The archived [rank-20 kernel receipt](receipts/rooted20-minimax-local.txt) and [rank-21 kernel receipt](receipts/rooteddepth21-sharp-local.txt) establish both complete sharp statements on Lean 4.33.1. Rank 21 uses source `af49bde492d25782fcc34e60e1d87450d8938e62`, with all six proof-group receipts on this branch. The later Python search and rank-20 Lean replay are independent confirmations. The December 7 audit matched the archived rank-21 principal source SHA-256 `3089c2eca5db41303e88ceffded2b93310fcbea33c2e03a985e3e6c7966ce3ed`.
