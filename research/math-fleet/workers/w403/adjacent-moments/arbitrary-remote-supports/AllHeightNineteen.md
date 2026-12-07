# Nineteen exceptional marks at unrestricted exponent heights

For every set \(T\) of 19 distinct positive exponents and every finite \(S\) of odd cardinality \(m\le13{,}333{,}335\),
\[
                  W_1(S)\ne W_3(T).
\]
The positions in either support are unrestricted. In particular the conclusion applies to every adjacent exceptional support of this size in the registered H1.

The [2,001 census](../leading-term/Cardinality2001.md) supplies the lower ordinary orders. For later orders, the independently normalized source in [the fifteen-mark packet](AllHeightFifteen.md), invoked with argument `19`, examines every permitted ordinary order and dyadic phase. Its complete result has 468,719 eligible pairs, 115,198,495 prefix nodes and 341 remaining prefixes at depth 62. The primary scaled-factor traversal independently has the same 468,719 eligible pairs, 115,197,263 nodes and 547 remaining prefixes at depth 60.

All 888 prefixes from both complete traversals are preserved in the linked receipts. A separate Python program reconstructs each state from the original moment recurrences at 280-bit precision. It then applies the same unbounded reciprocal-tail bounds with the mandatory distant-mark refinement. It uses 31 ordinary scaled rows, exact modular moments through bit 180, and outward rounding throughout. The reconstruction and continuation use arbitrary-size integers.

At every listed residual, the exact center \(c=(n+2)!2^{-k-1}\) satisfies \(c(m-1)>m\) and \(c(n+2)<2(n+1)\). Thus any feasible factorial mantissa lies strictly between 1 and 2. This fixes its dyadic normalization uniquely when the continuation reconstructs the factorial at a higher precision. Both inequalities are checked by exact integers in the continuation source.

The continuation visits 6,090 nodes, reaches depth 75 and leaves an empty frontier. A branch is discarded only by a necessary inequality for every finite extension of that prefix. The unrestricted-height theorem follows.

The recurrence identities, the \(4F\) fixed-point roundoff allowance, and the missing high-mark bound are proved in [AllHeightFifteen.md](AllHeightFifteen.md) and [AllHeightSevenNine.md](AllHeightSevenNine.md). For this size the exceptional terminal order is 21. All its factorials fit within the tested phase range, and the linked source retains the explicit distant-mark assertion for every eligible ordinary order. In the continuation, at least 31 distinct positive exponent positions are needed for a neglected modular contribution, so its valuation exceeds 181. The last retained ordinary scaled row is below one unit even at the smallest residual order \(43{,}857\).

Together with the preceding packets, this proves the conclusion for every odd exceptional size from 3 through 19 and every odd ordinary size at most \(13{,}333{,}335\). The remaining registered statement allows both cardinalities to grow without a bound.

The original question and moment formulation retain the credits to @kamijyojapan and @RoaringRagnar. The canonical lower-order contributions of @jknollm and @YizhiJiao enter through the cited base census.

[Primary prefix receipt](nineteen-primary.txt) · [Independent prefix receipt](nineteen-replay.txt) · [Arbitrary-precision continuation](complete_order_19.py) · [Exact continuation receipt](order-19-continuation.json).
