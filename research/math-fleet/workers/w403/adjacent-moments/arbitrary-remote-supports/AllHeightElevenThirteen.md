# All exponent heights at eleven and thirteen exceptional marks

For every exceptional support \(T\) of size 11 or 13, and every finite ordinary support \(S\) of odd size at most \(13{,}333{,}335\), \(W_1(S)\ne W_3(T)\). The exponent sets may have any gaps, minima, maxima, or adjacency. This uses the [2,001 base census](../leading-term/Cardinality2001.md) and the directed binary-prefix proof of [AllHeightSevenNine.md](AllHeightSevenNine.md) on all later odd ordinary orders.

| Exceptional size | Eligible ordinary order/phase pairs | Directed prefix nodes | Prefixes requiring a final check |
| --- | --- | --- | --- |
| 11 | 768,446 | 115,593,826 | 0 |
| 13 | 662,801 | 120,434,139 | 2 |

The primary program is the same recurrence and interval method described for seven and nine marks. The extended source enumerates the full range of phases below its 93-bit precision and also supports the reversed orientation, while the theorem in this article concerns exactly the two rows displayed. All the arithmetic operations fit in the same types and the same \(4F\) error bounds apply.

At size 13 the two remaining branches at depth 60 have ordinary orders \(1{,}894{,}909\) and \(2{,}215{,}015\). Each has already chosen 12 exceptional marks. If its last mark were at most 144, then \(W_3(T)<15!\,2^{\sum B+144}\), contradicted by the full ordinary term \(2^{m(m+1)/2}\). Its last mark is therefore greater than 144. The ordinary bits through 144 are uniquely reconstructed from \(W_3(B)\). A distinct 280-bit factorial computation and the complete rational complement factor then compare both entire moments, allowing all future reciprocal mass \(2^{-144}\) on both sides. Both intervals separate with positive exact margins. This closes the two branches at every possible final height.

The independent normalized-factor replay also completes the size-11 range. It visits 115,593,670 nodes, and leaves 16 prefixes at depth 62 because its complement precision is lower. A separate 280-bit calculation checks the entire ordinary and exceptional tail intervals at these exact prefixes and excludes all 16. Its smallest positive interval gap is recorded as an integer number of \(2^{-280}\) units. The calculation uses the full ordinary order, and leaves every high exponent unrestricted. The second broad size-13 traversal has further rounding-limited branches; the complete size-13 proof here is the primary traversal and its two rational residual checks.

For a finite-height alternative with arbitrary odd ordinary cardinality, put \(D=13{,}333{,}337\). The same conclusion follows whenever \(n\max T+\lceil\log_2((n+2)!)\rceil\le D(D+1)/2\), since the full ordinary monomial excludes \(m\ge D\).

This contributes actual cases of @kamijyojapan's registered adjacent-support question. The original weighted-subset representation belongs to @RoaringRagnar. The canonical order exclusions and the earlier base census retain the attributions to @jknollm and @YizhiJiao recorded in the linked sources. Ordinary cardinalities beyond the displayed range at unlimited exceptional height remain unresolved.

[Primary source](verify_all_height_11_13.cpp) · [Primary results](all-height-11-13-primary.txt) · [Size-13 residual source](complete_order_13.py) · [Size-13 results](order-13-residuals.json) · [Independent size-11 source](replay_all_height_11.cpp) · [Independent prefix results](all-height-11-replay.txt) · [Final size-11 checks](complete_order_11_replay.py) · [Size-11 completion](order-11-replay-residuals.json).