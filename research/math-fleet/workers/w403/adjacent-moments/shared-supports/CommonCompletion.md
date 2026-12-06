# Equal factorial moments with a bounded span of disagreements

For every fixed positive integer \(w\) there is an effective **finite list** of all pairs of finite positive-exponent supports \(S,T\), of odd cardinalities, for which \(W_1(S)=W_3(T)\) and \(S\mathbin{\triangle}T\) fits into a translate of \(w\) consecutive integers. The width restricts only the positions at which the supports differ. The common exponents, the translation, and both cardinalities are initially unrestricted. At \(w=100\) the list is empty. Independently of the width, a single exchange was excluded in the preceding paper. [Single exchange](SingleExchange.md) · [Registered adjacent-support problem](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)

## Bounding the translation and orders

Use positive exponents \(i\), weights \(2^i\), \(c=|S|,\ n=|T|,\ d=c-n,\ g=|d-2|,\ p=\min(c,n+2),\ q=p+g\). A putative equality has the same minimum \(R\) on the two sides. Their first disagreement is at \(R+1\), by reducing the two moments modulo \(2^{R+2}\). Equal nonempty supports give different moments. The equal-terminal-order case \(d=2\) is already excluded by the canonical theorem. [Predecessor equal-order proof](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145)

Let \(\Delta=\sum S-\sum T\), where each sum is of exponents. For \(d\ne2\), set \(\epsilon=1\) if \(d\le0\), and \(-1\) if \(d\ge4\). Write \(J=\epsilon(\Delta+1),\ K=2^J,\ P=(p+1)\cdots q\). Let \(A_v\) denote the full positive moment divided by its largest-degree monomial, with \(v\) its terminal factorial order. Equality means \(K A_p=P A_q\) in both orientations. Every \(A_v\) lies in \([1,M/(M-1))\), \(M=2^R\); indeed the degree-\(j\) reciprocal correction is bounded by \(1/(j!M^j)\). Thus \(P<2K\), \(2^J>P/2>1\), and \(p^g<P\).

All disagreements belong to \([R+1,R+w]\). Write \(\Delta=dR+E\), with \(|E|\le w(w+1)/2\). If \(d\ne0,2\), then \(\epsilon d=-|d|\), and \(J>0\) bounds \(R\) and \(J\) in terms of \(w\). If \(d=0\), \(J=E+1\) already bounds \(p\). Moreover \(P=(p+1)(p+2)\) is not a power of two, since \(p\) is odd and \(p+2\ge3\). The integer gap \(|P-K|\ge1\) and the normalized bounds imply \(M|P-K|<\max(P,K)\). Thus \(R\) is bounded in this last case too. There are finitely many choices of the absolute exclusive supports, the orders, and the common cardinality.

## Eliminating arbitrarily distant common marks

For any fixed set \(U\) and positive starting parameter \(b\), choose \(I\subseteq U\) with probability proportional to \(b^{\overline{|I|}}\prod_{i\in I}2^i\). Then
\[
 bW_{b+1}(U)/W_b(U)=b+\mathbb E|I|
   =b+|U|-\mathbb E|U\setminus I|.
\]
Conditionally on the other choices, the probability of omitting mark \(i\) is \(1/(1+2^i(b+j))\), where \(j\) is their chosen count. Hence the expected number omitted is less than one, since \(\sum_{i\in U}2^{-i}<1\). The derivative ratio therefore lies in \((b+|U|-1,b+|U|]\).

Fix exclusive supports \(A=S\setminus T,\ B=T\setminus S\). Inserting an available common weight \(x>0\) changes the ratio to
\[
 \frac{W_1(S)+xW_2(S)}{W_3(T)+3xW_4(T)} .
\]
As \(x\) increases this ratio is strictly increasing when \(d>2\), strictly decreasing when \(d<2\), by the disjoint derivative-ratio intervals. In particular the ratio with a fixed number of common exponents is strictly monotone when one exponent moves up. For coordinatewise ordered sorted tuples, move the largest coordinate first to avoid intermediate duplicates. The endpoints and the intermediate coordinates are chosen outside the fixed exclusive supports.

For an explicit terminating enumeration, fix the next \(k\) as-yet-undecided common exponents, with sorted earlier marks already included in the base sets \(S_0,T_0\). If \(k=0\), compare the two integers directly. Otherwise sending the \(k\) weights to infinity gives the exact rational limit
\[
 L=\frac{1^{\overline{k}}\,W_{1+k}(S_0)}
          {3^{\overline{k}}\,W_{3+k}(T_0)}.
\]
Divide each multiaffine moment by the product of those weights to obtain this limit. In the increasing orientation every finite ratio is strictly below \(L\). If \(L\le1\), this branch is closed. If \(L>1\), test the first \(k\) admissible exponents above a successively doubled starting position until their ratio exceeds 1. Every tuple whose first position is at least this cutoff dominates the test tuple, so only finitely many next exponents need to be tried. Reverse the comparisons in the decreasing orientation. Each recursion fixes one exponent. This proves the asserted effective finiteness for every width.

## Exact computation for a span of 100

The following additional estimates give the numerical result without direct enumeration at the potentially enormous orders in the finiteness proof.

**Exponent sums.** Write \(s=|d|\), \(y=\lfloor(w-s)/2\rfloor\). The maximum possible directed sum \(\epsilon\Delta\) is at most
\[
 E_s=-2s+y(w-1)-\tbinom y2-\tbinom{y+s}2.
\]
The favored exclusive set has size at most \(y\), and the unfavored set has \(s\) additional marks. Put the former at the largest available exponents, the latter at the smallest, in the common width interval. Adding one mark to both sets only increases this upper bound as long as they fit. The first possible exponent is at least 2; at a specified \(R\), subtract the additional \(s(R-1)\). In particular \(1\le J\le E_s+\epsilon\).

**Earlier complete ranges.** The canonical modulo-three restriction removes \(c\equiv1\bmod3\), as do the canonical singleton and equal-order results in their cases. For \(g=2\) use the completed \(p\le2^{1001}\) theorem. For \(4\le g\le20\) use the complete \(p\le2^{100}\) band. Otherwise the all-index cardinality-2,001 result covers \(p\le2001-g\). For \(R\ge14\) the existing weighted bound covers \(q\le13{,}333{,}333\). [Modulo three and singleton](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R1.lean) · [Final gap-two receipt](../sparse-cardinalities/quadratic-complete.json) · [Twenty-order theorem](../sparse-cardinalities/CompleteTwentyOrders.md) · [Two thousand and one](../leading-term/Cardinality2001.md) · [Minimum fourteen](../leading-term/WeightedSeparation14.md)

**Finite grid.** Each remaining row has \(p\ge2\). If \(r_v\) is the sum of the reciprocal weights on the side of order \(v\), its normalized expansion is the sum of \(e_j/(v(v-1)\cdots(v-j+1))\). Successive terms have ratio at most \(r_v/v\), by \((j+1)e_{j+1}\le r_v e_j\) and \((j+1)(v-j)\ge v\) for \(j<v\). Thus \(1\le A_v<(1-2/(vM))^{-1}\). It follows that \(pM|K-P|<2\max(K,P)\). In particular \(p^g<K<(p+g+1)^g\): for the lower bound use \(P(1-1/p)\ge(p+1)^g(1-1/p)>p^g\), and for the upper bound use \(P/(1-1/q)\le q^g/(1-1/q)<(q+1)^g\). Consequently taking one exact integer \(g\)-th root of \(2^J\) gives a list of at most \(g+1\) candidate smaller orders. The previous range, parity, modulo-three test, and minimum bound filter these integer candidates.

**The reciprocal grid.** Write \(A_v=1+r_v/v+e_v\). The geometric bound just proved gives \(0\le e_v\le1/(v(v-1))\), since \(r_v<1\). Therefore
\[
 \left|p(P/K-1)-(r_p-r_q)\right|
 \le \frac{|qK-pP|}{qK}+\frac1{p-1}+\frac{pP}{Kq(q-1)}. \tag{1}
\]
Every common reciprocal cancels in \(r_p-r_q\). The difference belongs to \(2^{-(R+w)}\mathbb Z\) because all disagreements lie below or at \(R+w\). Its absolute value is strictly below \(1/M\) because the shared minimum cancels and all exclusive reciprocals on either side lie at positions at least \(R+1\). The verifier checks this interval and the exact distance to the dyadic grid by integer cross multiplication.

**Binary prefixes.** Starting with the common minimum, grow both supports by one position \(e+1\). The moment difference at the current prefix is divisible by \(2^{e+1}\); the bit at that position says whether the two next occupancy bits must be different. Each insertion contributes an odd multiple of the new weight. Both compatible choices are explored. Raw elementary sums modulo \(2^{R+w+1}\) provide the parity. Degrees beyond \(\lceil\sqrt{2(R+w+1)}\rceil+1\) vanish because the minimum sum of \(j\) distinct positive exponents is \(j(j+1)/2\).

At each prefix, the remaining disagreement count \(d_{\rm rem}\) and the remaining exponent sum \(\Delta_{\rm rem}\) are known exactly from \(d,J\). Extremal assignments in the unused part of \([R+1,R+w]\) bound this remaining sum in both directions. For a terminal order \(v\), appending reciprocal \(u\) changes its normalized prefix from \(A_v\) to \(A_v+uA_{v-1}/v\). The implementation maintains enclosing intervals at scale \(2^{R+w+50}\), rounding every update outwards. It maintains 18 successive levels, using the universal interval \([1,(v-18)/(v-19)]\) for the final level. All orders passed to this calculation exceed 19. Adding all still-unseen reciprocal weights, including arbitrarily distant common ones, changes the prefix by at most \(2^{-e}/(v-2)\). Indeed the derivative with respect to any remaining reciprocal is \(A_{v-1}/v\le(v-1)/(v(v-2))\), and their sum is at most \(2^{-e}\). Disjoint intervals for \(K A_p\) and \(P A_q\) close the branch. A nonempty terminal frontier would be an unresolved case. All frontiers in this calculation are empty.

The second prefix computation evaluates each normalized partial moment as a single exact rational: on a prefix of \(k\) marks its numerator is \(W_{v-k+1}(\mathrm{prefix})\), and its denominator is \(v(v-1)\cdots(v-k+1)\) times the full prefix weight product. This implementation recomputes the ordinary and exceptional raw moments without modular truncation and uses the tighter exact tail bound \((v-1)2^{-e}/(v(v-2))\). It also obtains the remaining signed exponent-sum bounds by directly adding the available extremal positions. The two implementations use a shared leading grid.

At width 100, the directed factorial grid visits 22,098 integer power rows and 108,049 candidate orders. The minimum test retains 1,761 rows, yielding 3,228 minimum-exponent cases after accounting for the positional and previous proven bounds. The reciprocal tests leave 228. The rounded prefix computation visits 4,372 nodes; the exact rational computation visits 4,366. Both close each case by exponent 39 at the latest, and neither reaches a resource cutoff. The generic common-completion search is separately exercised on all 728 nonempty signed assignments of the six positions 2 through 7.

[Exact integer verifier](verify_common_span.cjs) · [Results and per-row frontiers](common-span-check.json)
