# A minimum-speed group must interact by its fourth coefficient

In a nonconstant positive-velocity identity \(W_1=W_3\), let \(u\) be the common smallest positive speed. At least one coefficient of degree \(2u,3u,4u\) has a contributing subset using a nonminimum positive velocity. Hence a second positive speed exists and it is at most \(4u\).

Let \(C,B\) be the fixed positive dyadic bases. At degree \(u\), \(W_2(C)\sum 2^a=3W_4(B)\sum 2^b\), with sums over the minimum-speed groups. The two multipliers are odd, and distinct equal-speed marks on each side have distinct offsets. Thus the least offsets on both sides agree. Subtract this common least offset from the minimum groups; their dyadic masks \(A,D\) are both odd. Fixed and moving masks are allowed to overlap.

If the claimed interaction fails, at degree \(qu\) only \(q\) minimum-speed marks and an arbitrary fixed subset can contribute, for \(q=0,1,2,3,4\). Cancel the common dyadic factor and \(q!\). The five necessary equations are
\[
 W_{q+1}(C)e_q(A)=\binom{q+2}{2} W_{q+3}(B)e_q(D).
\]
All weights of exponent at least 9 are invisible modulo 512. The five equations have no solution even at this precision.

At precision one, the fixed masks are empty and both minimum-speed masks contain 1. When extending by bit \(e\ge1\), choose the exceptional fixed bit. The \(q=0\) equation determines the ordinary fixed bit because its multiplier is \(W_2(C)\), odd. For \(q=2\), toggling the next ordinary moving bit changes \(e_2(A)\) by \(2^e e_1(A)\) with \(e_1(A)\) odd; the exceptional coefficient 6 is even. This determines the ordinary moving bit. The \(q=1\) equation determines the exceptional moving bit. Testing the remaining equations leaves \(2,4,8,8,8,8,8,0\) tuples at precisions 2 through 9.

An independent enumeration uses all 256 positive fixed exceptional masks and all 256 odd normalized ordinary moving masks. The \(q=0\) equation determines the fixed ordinary mask by inverting its odd-weighted digit map; the \(q=1\) equation determines \(D\) modulo 512 by modular inversion of \(3W_4(B)\). Of the 65,536 pairs, precisely 256 pass \(q=2\), eight additionally pass \(q=3\), and zero pass \(q=4\). Both calculations use different search recurrences and the same explicit elementary-symmetric formulas.

When exactly two speeds \(u<v\) contribute through degree \(4u\), their ratio obeys \(i u+l v=hu\) with \(h\in\{2,3,4\},i\ge0,l\ge1\); it belongs to \(\{4/3,3/2,2,3,4\}\).

This is a necessary condition on [one-dimensional families](RankOneCap.md) for @kamijyojapan's registered adjacent-support problem. The earlier moment and triple contributions are due to @RoaringRagnar, @YizhiJiao and @jknollm.

[Both enumerations](verify-four-coefficients.cjs) · [Precision-by-precision results](four-coefficient-check.json)
