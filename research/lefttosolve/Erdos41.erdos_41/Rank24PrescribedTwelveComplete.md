# Exact rank-24 price after twelve fixed terms

Prescribe the initial increasing row $[0,4,7,27,32,93,137,212,355,500,667,1121]$. Among all length-24 integer $B_3$ extensions, the minimum of $\max_{1\le i\le24}a_i/i^3$ equals **3411/2662**. One attaining row is

$$[0,4,7,27,32,93,137,212,355,500,667,1121,1810,3284,3856,4892,5891,7234,8742,10034,11394,13644,15017,16551].$$

Its 2,600 unordered triple sums with repetitions are distinct. Equality occurs only at rank 22, where $13644/22^3=3411/2662$. The file TwentyFour3411Upper.lean contains the existing Lean upper certificate.

For a strict improvement, the thirteenth site is at most 2815. Direct triple enumeration gives exactly 429 admissible choices. Nineteen pinned source receipts cover all 429 once each at tested thresholds at least 3411/2662. Their counts total 703,948,190 nodes. The threshold varies in some earlier subtrees because each solved child can tighten the incumbent. The aggregator proves that every final subtree threshold still covers the target strict threshold. Including admissible children beyond the necessary cap visited by earlier searches gives 457 recorded children and 711,202,575 nodes.

The independent aggregation command is `node verify_rank24_twelve_complete.cjs .`. All source receipts are present together in commit 234b0b5983216ffd7bc0f23a672a532cd8c35ab2. The checker reconstructs the 429-site root partition without the signed masks, confirms full disjoint coverage, checks thresholds, and checks the attaining row by direct triple sums and exact rational comparisons. A second native positive-bitset traversal of the deep suffix trees is recorded separately as it progresses. The lower bound in this result is native and applies to the prescribed twelve terms.
