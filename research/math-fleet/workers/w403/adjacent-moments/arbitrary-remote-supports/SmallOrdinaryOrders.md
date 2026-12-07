# Small ordinary supports against arbitrarily high exceptional exponents

Let \(S,T\) be finite sets of distinct positive integer exponents. Suppose \(|S|\) is odd and at most 13, and \(|T|\) is odd and at most \(13{,}333{,}333\). Then
\[
                         W_1(S)\ne W_3(T).
\]
The positions, gaps and adjacency of both sets are unrestricted.

The canonical modulo-three obstruction already excludes ordinary cardinalities congruent to 1 modulo 3. In detail, if \(\sigma=\sum_{i\in S}2^i\bmod3\), then
\[
 W_1(S)\equiv1+\sigma+\sigma^2-|S|\pmod3,\qquad W_3(T)\equiv1\pmod3.
\]
The values of \(\sigma+\sigma^2\) are 0 and 2, so ordinary sizes 1, 7 and 13 are excluded. This is the earlier canonical arithmetic restriction, retained with its existing attribution.

## Complete remaining order ranges

The [2,001 census](../leading-term/Cardinality2001.md) covers the lower exceptional orders. The two independently rounded traversals then test every odd exceptional terminal order \(m=|T|+2\) from 2,003 through 13,333,335. Their fixed small ordinary sizes are 3, 5, 9 and 11.

| Ordinary size | Eligible terminal-order/phase pairs | Primary nodes | Independent nodes | Independent prefixes requiring completion |
| --- | --- | --- | --- | --- |
| 3 | 3,901,682 | 110,751,852 | 110,751,816 | 0 |
| 5 | 2,146,547 | 121,699,433 | 121,699,229 | 0 |
| 9 | 1,131,242 | 132,909,058 | 132,908,774 | 0 |
| 11 | 915,837 | 136,167,771 | 136,167,227 | 4 |

The two sources accept the arguments `-3 -5 -9 -11` for this orientation. The source-level sign selects which side has the fixed small cardinality. Both recurrences use the exact larger terminal order \(m\) in every reciprocal-factor denominator. The exceptional direct moment uses \((3)_j\), and the ordinary direct moment uses \(j!\).

The primary traversal has no live branch in any of the four rows. The independent traversal has four rounding-limited prefixes only in the size-11 row. A separate 280-bit reconstruction bounds their full unlimited tails and excludes all four immediately at depth 62. Its modular update uses the reversed ordinary and exceptional coefficients explicitly. The completion receipt records the exceptional terminal orders \(1{,}428{,}691\), \(2{,}670{,}209\), \(9{,}637{,}635\) and \(9{,}917{,}385\).

The directed interval method and rounding proof are those of [AllHeightSevenNine.md](AllHeightSevenNine.md). Saturation of the small support before the final depth is impossible by the full large-support monomial. The optional distant-mark refinement in the four-prefix completion follows [AllHeightFifteen.md](AllHeightFifteen.md). Thus every discarded branch represents an inequality valid for all its finite extensions, however high their remaining marks.

The displayed upper bound is on the exceptional cardinality. Together with the small-exceptional packets, this gives two differently oriented rectangles of actual all-height exclusions in the registered problem. Both original registered cardinalities remain unrestricted beyond those rectangles.

The original moment formulation and question retain the credits of @RoaringRagnar and @kamijyojapan. The earlier arithmetic and base-census contributions of @jknollm and @YizhiJiao are retained through the linked canonical work.

[Primary source](verify_small_ordinary.cpp) · [Primary receipt](small-ordinary-primary.txt) · [Independent source](replay_small_ordinary.cpp) · [Independent receipt](small-ordinary-replay.txt) · [Exact completion](complete_small_ordinary.py) · [Completion receipt](small-ordinary-residuals.json).
