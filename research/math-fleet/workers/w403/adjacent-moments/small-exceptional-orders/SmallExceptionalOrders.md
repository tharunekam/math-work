# Height-unrestricted exclusions at three and seven exceptional marks

Let \(S,T\) be finite sets of distinct positive dyadic exponents, with \(W_d\) as in [the five-mark proof](../five-mark-orders/FiveMarkOrders.md). For either \(|T|=3\) or \(|T|=7\), every odd ordinary cardinality \(|S|\le13{,}333{,}335\) satisfies \(W_1(S)\ne W_3(T)\). There is no restriction on any exponent or gap. Both checks cover every possible minimum directly.

For **every finite odd ordinary cardinality**, including all larger orders, the following suffices:

| Exceptional marks | Greatest exceptional exponent at most |
|---:|---:|
| 3 | 44,444,472,222,226 |
| 5, from the [separate certificate](../five-mark-orders/FiveMarkOrders.md) | 22,222,236,111,114 |
| 7 | 14,814,824,074,077 |

The results hold without adjacency and therefore apply to both formal residuals of [@kamijyojapan’s adjacent-support problem](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean). At order three the accepted reduction's narrow residual starts at five, so only its non-narrow residual remains relevant. The previous [adjacent triple certificate](../arbitrary-remote-supports/TripleHundredMillion.md) covered greatest exponent at most 100 million for all odd ordinary orders. The [minimum-14 theorem](../leading-term/WeightedSeparation14.md) established the high-minimum range for the cardinality grid. These two new computations also cover the low minima and non-adjacent shapes. Earlier finite work includes @YizhiJiao and @jknollm; the moment formulation follows @RoaringRagnar.

| \(|T|\) | Exact primary heads | Primary nodes | Deepest exponent | Independent heads | Independent nodes | Deepest exponent |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1,517,995 | 12,210,206 | 31 | 1,517,998 | 11,813,305 | 32 |
| 7 | 780,567 | 18,151,255 | 44 | 780,572 | 27,480,839 | 46 |

Each computation examined all 4,443,778 odd orders \(2001<m\le13{,}333{,}335\) outside the [canonical mod-three exclusion](https://github.com/lefttosolve2/open-math-agents/blob/8cb6cf8a3427e9a5eef03a00c462e14676b075bf/reductions/oeis-a359795.R1.H2.R1.lean). The small orders have an independent [all-height proof](../leading-term/Cardinality2001.md). The modulo-three calculation can also be read directly: if \(z=\sum_{a\in S}2^a\bmod3\), then \(W_1(S)-1\equiv z+z^2-m\), whereas \(W_3(T)\equiv1\). Hence \(m\equiv z(z+1)\in\{0,2\}\bmod3\).

## Certified search

Let \(q=|T|+2\), \(M=2^R\) for the common minimum exponent \(R\), and \(A_p\) the normalized positive reciprocal correction of terminal order \(p\). As in the five-mark proof,
\[
 1+\frac1{pM}\le A_p<(1-2/(pM))^{-1}.
\]
For the orders tested, the leading ratio \(F=m!\,2^J/(q!/2)=A_q(T)/A_m(S)\) satisfies \(1<F<q/(q-1)\). To identify its integer shift use the dyadic powers immediately at and above \(q!/2\)'s leading bit. More explicitly, if \(L=2^{\lfloor\log_2(q!/2)\rfloor}\), compare the outward normalized factorial mantissa multiplied by \(L\) and \(2L\) against \(q!/2\). Smaller and larger shifts are excluded by the exact mantissa bounds and \(1<F<q/(q-1)\); all endpoints are separated for \(q=5,9\). The programs check this normalization and reject an interval straddling the reference rather than discarding possible solutions. The upper \(qM/(qM-2)\) decreases with \(R\); each minimum loop stops only once it is below the factorial lower bound. The independent implementation's largest candidate minimum was 19 for each size.

Both programs use the rigorously directed prefix rules from the [five-mark proof](../five-mark-orders/FiveMarkOrders.md), with the terminal order set to \(q\). Their low binary parity generators and reciprocal arithmetic are independent. The 160-bit implementation calls the original [large-order prefix routine](../leading-term/large_order_prefix.cjs). The 192-bit factorial implementation directly expands the low ordinary and exceptional moments from their positive subsets. It evaluates the full known exceptional reciprocal polynomial exactly as a rational polynomial before rounding outwards. It cannot accept all \(n\) exceptional marks in a prefix of length 52: that would imply \(W_3(T)<q!\,2^{52n}\), smaller than the forced ordinary monomial \(2^{m(m+1)/2}\). Every remaining choice of the next exceptional bit is considered, and the ordinary bit is determined by the two moments modulo the next power of two. For its ordinary reciprocal prefix it keeps the first four terms with the geometric remainder proved in the earlier certificate. Its fixed-point denominator has at least \(4\cdot52\) binary places, so the first four known elementary coefficients are exact dyadics. Every search frontier became empty before either budget.

For \(|S|\ge K=13{,}333{,}337\), its \(K\) smallest exponents have sum at least \(KR+\binom K2\), and \(K!>q!\). The exceptional exponent sum satisfies \(\sum T\le R+(n-1)H-\binom{n-1}2\) for \(n=|T|\) and \(H=\max T\). Thus \(\sum T\le KR+\binom K2\), which makes the ordinary leading monomial too large, whenever
\[
 H\le \left\lfloor\frac{K(K+1)/2-1+\binom{n-1}{2}}{n-1}\right\rfloor .
\]
This yields all three entries in the height table. No numerical roots or floating-point logarithms enter the certificates. The results leave larger ordinary order with sufficiently large exceptional exponents, and other exceptional cardinalities, unresolved.

[Primary verifier](verify-small-primary.cjs) · [Independent verifier](verify-small-independent.cjs) · [Exact batch results](small-order-check.json)
