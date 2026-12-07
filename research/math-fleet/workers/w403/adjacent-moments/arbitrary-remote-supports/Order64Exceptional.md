# Excluding the smaller-exceptional order 64 at gap two

For \(K=64,\ Q=66\), an exceptional smaller side would have 61 exceptional and 65 ordinary moving marks. We exclude that orientation for every positive set of velocities and every height. Together with [the earlier gap test](StationarySupportDecision.md), order 64 can only remain at gap two with the smaller side ordinary. The argument below does not exclude that opposite orientation.

The earlier [smaller-ordinary theorem](SmallerOrdinaryTerminal.md) excludes the opposite orientation at \(K=64\) because its binary exponent is even. Together with the [small-order table](MovingOrderBand.md), the two results exclude every possible orientation and gap at \(K=64\). The [separate divisibility and formalization note](OrdinaryTerminalCongruences.md) records the exact combination.

Let \(c,b\) be the ordinary and exceptional stationary counts. They are positive and even. The prior [falling-factorial bound](StationarySupportDecision.md) gives \(c\le155808,\ b\le2c-1\); equivalently the first bound is the largest \(c\) such that \((c+65)(c+64)(c+63)(c+62)<2^{69}\). From [the order-localization identity](StationaryOrderLocalization.md) at gap two, the least larger-side stationary exponent is \(A-1=5\). The constant equation forces the same least exponent on the other side. Hence both sums of reciprocal weights are \(<1/16\).

Put \(W_d(S)=(d)_m P_S A_d(S)\) for \(m=|S|\), as in [the general count estimate](StationaryCountGrowth.md). If \(n=d+m-1>0\), the complement expansion gives
\[
  1\le A_d(S) \le \sum_{j=0}^{m}
       \frac{(\sum_{i\in S}2^{-i})^j}{j!\,n^{\underline{j}}}
  < \frac{1}{1-1/(16n)}.
\]
Indeed \((i+1)(n-i)\ge n\) for \(0\le i<j\le n\). Also \(A_d\) decreases when \(d\) increases.

The two moment equalities are \(W_1(C)=W_3(B)\) and \(W_{64}(B)=65W_{66}(C)\). On dividing the two normalized moments, we obtain
\[
 1-\frac1{16c} \ \le\
 \frac{128(b+3)\cdots(b+63)}{(c+1)\cdots(c+65)}
 \ \le\ \frac1{1-1/[16(b+2)]}.
\]
In addition, writing \(R=(b+2)!/(2c!)\), the integer difference of the two stationary exponent sums forces a power of two in the closed interval
\[
  \left[R(1-1/(16c)),\ R/(1-1/[16(b+2)])\right].
\]
Of all 77,904 possible even values of \(c\), the first condition leaves only 95 pairs \((c,b)\). The second excludes all 95. These necessary tests use outward closed endpoints.

The same 95 pairs also fail a sharper version of the first inequality by itself. For \(r=\sum 2^{-i}\), \(n=d+m-1\) and an order increase \(j\),
\[
 0\le A_d-A_{d+j}\le \frac{j}{n}\frac{(r/n)(1+r/n)}{(1-r/n)^3}\le \frac{2jr}{n^2}
\]
when \(r/n\le1/16\). To see this, in complement degree \(i\ge1\) the relative change in the reciprocal falling factorial is at most \(ji/(n-i+1)\le ji^2/n\); now use \(\sum_{i\ge1}i^2z^i=z(1+z)/(1-z)^3\). As \(A_d\ge1\), the normalized quotient \(A_{d+j}/A_d\) is at least \(1-2jr/n^2\). Consequently the same top-ratio interval can use \(130/(16c^2)\) and \(122/(16(b+2)^2)\) in place of \(1/(16c)\) and \(1/(16(b+2))\). Restricting this stronger test to the 95 already large pairs avoids small-size sign issues. It excludes all 95 using only two integer products of lengths 65 and 61. Thus the factorial-power comparison is an independent way to finish the exclusion.

The JavaScript replay advances the two products by exact integer recurrences, moving the lower cutoff for \(b\) monotonically. For the second inequality it bounds the factorials by 95-bit integer mantissas and exact powers of two. Each normalization floors a lower mantissa and ceilings an upper one; exponent offsets cancel from the test for *some* power of two. The independent Python implementation builds each falling product separately, binary-searches the possible even \(b\), and computes its independent factorial enclosures from 256-factor blocks at 90 bits. Both return the same close pairs and zero survivors. This avoids constructing a stationary mask hundreds of thousands of bits long.

[JavaScript](verify-order64-counts.cjs) · [Independent Python](verify-order64-counts.py) · [Exact comparison](order64-count-check.json)
