# Every adjacent triple at all heights through ordinary order 13,333,335

Let \(T\) contain three distinct positive integer exponents, including an adjacent pair. For every finite \(S\) of odd size \(m\le13{,}333{,}335\),
\[
                         W_1(S)\ne W_3(T)
\]
at **every exponent height**. In addition, with no bound on the ordinary cardinality or on its exponents, the same conclusion holds for every such \(T\) of maximum exponent at most **29,629,648,148,148**. The corresponding largest registered index is one smaller. These conclusions refine @kamijyojapan's adjacent-support question using @RoaringRagnar's moment representation. @YizhiJiao previously treated the bounded-range triple theorem. Neither the full unrestricted-order, unrestricted-height triple statement nor the entire registered wide residual is claimed here.

The [2,001 census](../leading-term/Cardinality2001.md) covers \(m\le2001\) and the [minimum-14 certificate](../leading-term/WeightedSeparation14.md) covers every higher minimum in the stated cardinality range. The earlier [100-million triple certificate](TripleHundredMillion.md) covers smaller heights. What remains has least exponent \(1\le a\le13\) and is either \(\{a,a+1,h\}\) or \(\{a,h,h+1\}\) with \(h>128\). Thus its low exceptional support \(B\) has just 26 possibilities. In the first form \(B=\{a,a+1\}\); in the second \(B=\{a\}\).

Use the normalized complement factor \(A_p\) of [GlobalOrderCounting.md](GlobalOrderCounting.md). A putative equality gives
\[
              m!\,2^s A_m(S)=60 A_5(T)
\]
for an integer \(s\), because \((3)_3=60\). The first 128 ordinary bits are the ordinary low decoder of \(W_3(B)\). Call this finite set \(L\). The unknown tail weights have reciprocal sum at most \(2^{-128}\). Therefore
\[
 A_m(L)\le A_m(S)\le A_m(L)+4\,2^{-128}/m,\quad
 A_5(B)\le A_5(T)\le A_5(B)+4\,2^{-128}/5 .
\]
These bounds follow by grouping the positive complement expansion by the number of tail factors. In degree one or higher its total increase is at most \(2(w/p)/(1-w/p)\) for tail mass \(w\). The second verifier decodes 64 ordinary bits and uses the corresponding bound \(2^{-64}\) there; it still uses the known 128-bit separation on the exceptional side.

The first exact replay brackets \(m!\), up to an exact accumulated power of two, between directed 90-bit mantissas. At every integer multiplication it rounds the lower endpoint down and the upper endpoint up. For each odd \(2{,}003\le m\le13{,}333{,}335\), the only normalized target centers are \(60A_5(B)/2^k\) with \(k=5,6\): \(1\le A_m(S)\le m/(m-1)\), the factorial mantissa is in the interval starting at 1 and ending within rounding error of 2, and \(60\le60A_5(T)\le75\). The accumulated directed width is explicitly retained. Tests outside the two shifts follow already from these disjoint ranges. A sorted coarse interval for the target centers leaves 128 order/base/shift triples among 6,665,667 tested orders. Comparing the complete rational \(A_m(L)\) with its upper tail allowance excludes all 128. The closest separation was still 3,829,420,162,072,956,314 fixed-point units at precision \(2^{90}\), for \(m=11{,}657{,}093\) and \(B=\{5\}\).

The independent JavaScript verifier instead maintains an upper 70-bit mantissa \(z\), with true lower bound \(z-3m\) in its current dyadic scale: each upward rounding grows the relative error by at most a factor \(1+2^{-70}\), so the accumulated relative loss from the upper bound is at most \(m2^{-70}\), and \(z\le 2^{71}\). It compares the linear and quadratic terms from the 64-bit low prefix, bounding all higher terms by \(1/(m^2(m-1))\), and the changes in the first two elementary symmetric coefficients by \(2^{-64}\) each. Its 128 coarse cases all fail. Its closest case is the same order, base and shift. The two programs use different mantissa normalizations, prefix widths and final enclosures.

Finally \(W_1(S)\ge 2^{m(m+1)/2}\), while \(W_3(T)<120\,2^{3\max T}<2^{3\max T+7}\). For the next possible odd cardinality \(m=13{,}333{,}337\), the stated cap on \(\max T\) satisfies \(3\max T+7\le m(m+1)/2\). This excludes all larger ordinary orders in the finite-height conclusion.

[Directed rational scan](verify_all_height_adjacent_triples.py) · [Recorded output](all-height-adjacent-triples.json) · [Independent one-sided scan](replay_all_height_adjacent_triples.cjs) · [Second output](all-height-adjacent-triples-replay.json).