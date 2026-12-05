# Prescribed depth-fourteen optimum through ranks 20–22

Fix the increasing prefix `[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566]`. For a terminal rank (N), minimize the largest one-based ratio (a_i/i^3) over all increasing (B_3) rows of length (N) extending this prefix. The following finite computational results were reproduced by exhaustive enumeration. The Lean kernel has verified all three attaining witnesses in `Rooted20To22Upper`. At rank 20, `Erdos41.RootedDepth20Minimax.sharp` proves the ordinary finite minimax statement, including its universal lower bound. At ranks 21 and 22 the lower bounds in this note currently come from enumeration.

| Final rank | Minimum ratio | Rank of equality | Unique tail at that ratio |
| ---: | ---: | ---: | --- |
| 20 | 7330/6859 | 19 | 2704, 4347, 4979, 6088, 7330, 8483 |
| 21 | 10704/9261 = 3568/3087 | 21 | 3141, 4501, 5133, 6589, 7921, 8993, 10704 |
| 22 | 12861/10648 | 22 | 2704, 3946, 4578, 6460, 8193, 9358, 11084, 12861 |

For a proposed ratio (p/q), the strict integer deadline at rank (i) is `(p*i^3-1) div q`. The inclusive deadline is `(p*i^3) div q`. The strict tree is empty at the final rank in all three cases. Each inclusive tree has exactly one final row. Direct enumeration of its nondecreasing triples verifies respectively 1540, 1771, and 2024 distinct sums, including triples with repeated summands.

## Exact tree counts

Counts start at rank 15.

| Rank | Strict deadlines | Strict level counts | Inclusive level counts |
| ---: | --- | --- | --- |
| 20 | 3606, 4377, 5250, 6232, 7329, 8549 | 110, 591, 586, 124, 7, 0 | 110, 591, 586, 124, 8, 1 |
| 21 | 3900, 4734, 5678, 6740, 7927, 9246, 10703 | 256, 2878, 8706, 6806, 1835, 117, 0 | 256, 2878, 8706, 6806, 1835, 117, 1 |
| 22 | 4076, 4947, 5934, 7044, 8284, 9662, 11185, 12860 | 389, 6986, 33089, 49763, 25550, 4013, 176, 0 | 389, 6986, 33089, 49763, 25550, 4013, 176, 1 |

For each existing row (A), the traversal forms the old three-sum mask. With (x) larger than all entries of (A), it rejects (x) if either (x+a+b=c+d+e) or (2x+a=c+d+e), where the five old positions may repeat. These exclusions suffice for a valid nonempty old row. Cancelling the same number of new copies on both sides leaves an old collision, or a collision with new copies on just one side. A shorter collision can be padded by the same old element on each side. Three copies of a new maximum exceed an all-old triple.

## Smaller specifications for the existing Lean tree checker

The lower bounds need only sound exclusions. The following strict trees omit most two-copy checks yet still terminate empty.

| Rank | Candidates at which to check the two-copy mask | Relaxed terminal level counts |
| ---: | --- | --- |
| 20 | none | 110, 656, 900, 264, 18, 0 |
| 21 | 6055, 6080, 10357, 3781, 3944, 4178 | 256, 3063, 11286, 11016, 3490, 293, 0 |
| 22 | 4127, 5450 | 389, 7327, 40556, 72821, 44292, 8444, 461, 0 |

For rank 22 the unrestricted one-copy tree has exactly two strict terminal rows. Its two violating adjacent pairs are (3617,4127) and (4940,5450). Both share the equation (2x+546=1566+2y) with (x=y+510). The checked generic exclusion in `FrontierExactBitset.sparse_excludes` accepts both candidates in its finite list of special entries.

Run `node rooted_14_frontiers_20_22.mjs` to reproduce all strict and inclusive counts, relaxed counts, unique tails, and direct triple checks. The kernel receipts for the witnesses and the rank-20 search shards are in `receipts/rooted20-to22-upper-local.txt` and `receipts/rooted20-strict-tree-local.txt`. The combined sharp statement is recorded in `receipts/rooted20-minimax-local.txt`. These results quantify a finite maximum for one fixed initial row. Erdős 41 asks about the asymptotic counting function for every infinite B₃ set.
