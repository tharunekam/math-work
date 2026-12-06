# All five-mark exceptional supports through ordinary cardinality 13,333,335

For any five distinct positive exceptional exponents \(T\), and any odd ordinary set \(S\) with \(|S|\le13{,}333{,}335\), one has \(W_1(S)\ne W_3(T)\). All exponents and all gaps are unrestricted. If the greatest exceptional exponent is at most **22,222,236,111,114**, the same conclusion holds for **every finite odd ordinary set**, however large. The original assumption of an adjacent pair is unnecessary.

Here \(W_d(U)=\sum_{I\subseteq U}(d)_{|I|}2^{\sum I}\) and \((d)_j\) is the rising factorial. Exponents are \(i+1\) on the registered index scale. This excludes both the non-narrow and narrow order-five cases in the stated ranges in the [stock-accepted W403 reduction](../registered-reduction-budget/reductions/oeis-a359795.R1.H2.R3.H1.R1.lean). The original adjacent statement is due to @kamijyojapan. The moment formulation follows @RoaringRagnar; @YizhiJiao and @jknollm contributed earlier reductions and finite cases.

The [2,001-cardinality theorem](../leading-term/Cardinality2001.md) and [near-diagonal theorem](../sparse-cardinalities/CompleteTwentyOrders.md) already exclude the small odd examples used to illustrate the [four-positive height formula](../arbitrary-remote-supports/FourPositiveHeights.md). The new computation starts at 2,003 ordinary elements and includes all minima. The previous [minimum-14 theorem](../leading-term/WeightedSeparation14.md) covered this large order range only when the least exponent was at least 14.

| Exact computation | Accepted ordinary orders after the mod-three exclusion | Factorial/minimum candidates | Prefix nodes | Deepest exponent | Unresolved |
|---|---:|---:|---:|---:|---:|
| 160-bit factorial bounds, minima 1–13 | 4,443,778 | 1,029,903 | 16,017,124 | 37 | 0 |
| Independent 192-bit factorial bounds and direct reciprocal expansion, every minimum | 4,443,778 | 1,030,012 | 20,677,006 | 38 | 0 |

## Locating the only possible leading ratio

Let \(m=|S|\), \(R=\min T,\ M=2^R\). A numerical equality forces \(\min S=R\) since the least nonconstant binary digit on both sides comes solely from its singleton. The [canonical mod-three exclusion](https://github.com/lefttosolve2/open-math-agents/blob/8cb6cf8a3427e9a5eef03a00c462e14676b075bf/reductions/oeis-a359795.R1.H2.R1.lean) eliminates \(m\equiv1\bmod3\).

After division by its full monomial, a moment of terminal order \(p\) has correction
\[
 A_p(U)=\sum_{j=0}^{|U|}\frac{e_j(2^{-u}:u\in U)}{p(p-1)\cdots(p-j+1)}.
\]
The two terminal orders here are \(m\) and 7. Since the reciprocal sum is less than \(2/M\) and \(j!\,p(p-1)\cdots(p-j+1)\ge p^j\), one has
\[
 1+\frac1{pM}\le A_p(U)<(1-2/(pM))^{-1}.
\]
Thus \(F=m!\,2^J/2520=A_7(T)/A_m(S)\) for an integer \(J\). For \(m>2001\), \(1<F<7/6\): the lower inequality follows by multiplying \((1+1/(7M))(1-2/(mM))\), and the upper by the preceding bounds with \(M\ge2\). As \(2048<2520F<4096\), exactly one power-of-two shift of the factorial is possible.

Both programs compute outward rational enclosures of successive factorials by multiplying their lower and upper bounds and rescaling by an exact power of two. The upper division rounds up, the lower rounds down. The programs use different precisions and keep every batch endpoint. Each verifies the mantissa lies in \([1,2.001]\) in its chosen scale; even a power-of-two crossing near an endpoint cannot introduce a second shift in the target range. The first program uses the required lower and upper corrections to restrict \(F\) and calls the [previous stock of directed prefix equations](../leading-term/large_order_prefix.cjs) only for surviving rows. Its run covers \(1\le R\le13\), using the earlier minimum-14 theorem above that. The independent program covers every \(R\). It increases \(R\) until its factorial lower ratio is strictly above \(7M/(7M-2)\), a decreasing upper bound. It checks that each investigated factorial enclosure lies strictly above 1 whenever it has not already been excluded. The greatest surviving initial exponent in that replay was 20.

## Independent finite-prefix certificate

The second program recomputes ordinary and exceptional moments modulo \(2^{46}\) by ordinary subset elementary-symmetric recurrences on each visited prefix, independently of the other program's binary state. At the next exponent \(h+1\), insertion into either side toggles bit \(h+1\): its multiplier is \(d W_{d+1}\) with \(d\) and \(W_{d+1}\) odd. Once the exceptional insertion choice is made, the ordinary choice is uniquely determined. Both possibilities are explored when compatible with capacities.

For its independent real comparison it computes the first four elementary coefficients of prefix reciprocals exactly in units \(2^{-192}\). At its maximum depth 44, every product of at most four reciprocal weights is an integer in this scale. Dropping the four integer-division remainders gives a lower bound and costs at most four units in the upper bound. On the ordinary side, all higher degrees of the known prefix contribute at most \(1/(m^4(m-1))\), since the total reciprocal mass is less than 1. The exceptional prefix contains at most four marks: all five exponents at most 44 would give \(W_3(T)<2\cdot2520\,2^{220}\), while \(W_1(S)\ge2^{m(m+1)/2}\). Thus the four retained degrees include its entire known correction.

If \(c\) marks are known through \(h\), the reciprocal mass of all future marks is at most \(2^{-h}\). For a fixed term choosing \(j\le c\) known marks, extensions multiply its upper bound by at most \((1-2^{-h}/(p-c))^{-1}\), using the same factorial inequality for \(p-j\). This bounds every infinite-height completion. A branch is discarded only when the two directed correction intervals, after multiplying by the factorial bounds, are disjoint. No survivor reached the independent depth limit. Stopping at an empty frontier certifies all possible larger exponents.

## Removing the ordinary-cardinality assumption up to an explicit exceptional height

Put \(K=13{,}333{,}337\), the first odd cardinality above the scan. If \(|S|\ge K\), its first \(K\) marks have sum at least \(KR+\binom K2\). Their monomial alone contributes \(K!\,2^{KR+\binom K2}\). On the other hand \(W_3(T)<2\cdot2520\,2^{\sum T}\). Hence \(\sum T\le KR+\binom K2\) already makes equality impossible. For \(H=\max T\), the other four distinct positions above the minimum yield \(\sum T\le R+4H-6\). Since \(R\ge1\), it suffices that
\[
 H\le \left\lfloor\frac{K(K+1)/2+5}{4}\right\rfloor
 =22{,}222{,}236{,}111{,}114.
\]
This applies to every five-mark exceptional shape. The statement about the registered H1 remains open for larger ordinary order and sufficiently large exceptional exponents; its other exceptional cardinalities are separate.

Run the two Node verifiers in this directory to check every batch from the initial factorial and compare it to the archived results. [Primary checker](verify-five-primary.cjs) · [Independent checker](verify-five-independent.cjs) · [Exact results](five-mark-check.json)
