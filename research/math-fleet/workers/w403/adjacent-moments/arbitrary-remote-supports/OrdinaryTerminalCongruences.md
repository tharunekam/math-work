# Congruences for the smaller ordinary terminal

The [earlier smaller-ordinary theorem](https://github.com/tharunekam/math-work/blob/06ad153591f0d4e72eee20b90c39561e336571a6/research/math-fleet/workers/w403/adjacent-moments/arbitrary-remote-supports/SmallerOrdinaryTerminal.md) already proved that an ordinary smaller terminal \(K=2^A\) requires odd \(A\), uniformly over all gaps, heights and speeds. The [earlier orientation table](https://github.com/tharunekam/math-work/blob/7f627ff51d7d9150c87c3556f27237c36cef9a22/research/math-fleet/workers/w403/adjacent-moments/arbitrary-remote-supports/MovingOrderBand.md) lists no smaller-ordinary case at 64 and no smaller-exceptional case at 32. In particular, the subsequent [order-64 count proof](Order64Exceptional.md) had already closed \(K=64\) entirely by eliminating the remaining smaller-exceptional orientation. The work below gives the exact \(K-1\) and moving-population divisors, a [core Lean formalization](OrdinaryTerminalCongruences.lean) of the modular exclusions, and a different finite count certificate for the earlier \(K=32\) result. These facts concern positive affine families in @kamijyojapan's registered question; isolated collisions remain outside their scope.

Let \(C,B\) be the ordinary and exceptional stationary masks, of cardinalities \(c,b\); \(D,E\) are those masks ordered by smaller and larger terminals. Write \(M=W_1(C)=W_3(B)\). The exact top equation from [the preceding reduction](StationarySupportDecision.md) is
\[
 W_K(D)=F\,W_{K+g}(E),\qquad F=\operatorname{oddpart}\!\left(\prod_{i=0}^{g-1}(K+i)\right).
\]
For each fixed finite mask \(S\), the expression \(W_X(S)\) belongs to \(\mathbb Z[X]\): each coefficient in its subset expression is the rising factorial \(X(X+1)\cdots(X+j-1)\). Thus the order can be reduced modulo any positive integer, including at zero and negative arguments. In particular \(W_0(S)=1\), \(W_{-1}(S)=1-\sum_{e\in S}2^e\) and \(W_3(S)\equiv1\bmod3\).

At gap two and with \(D=C\), the top equation is \(W_K(C)=(K+1)W_{K+2}(B)\). Reduction modulo \(K-1\) gives \(M\equiv2M\), so
\[
                            K-1\mid W_1(C)=W_3(B).
\]
If \(A\) is even then \(3\mid K-1\) but \(3\nmid W_3(B)\). For any gap \(g\ge3\) with \(A\) even, \(K+2\) is divisible by 3, so \(3\mid F\), whereas \(W_K(C)\equiv W_1(C)=M\equiv1\bmod3\). This proves the full orientation exclusion.

More generally \(K+1\mid F\) since \(K+1\) is odd and \(g\ge2\). Hence in **either** orientation the smaller stationary mask satisfies
\[
                      \sum_{e\in D}2^e\equiv1\pmod{K+1}.
\]
Write \(s_S=\sum_{e\in S}2^e\bmod3\). In characteristic 3, only terms of sizes 0, 1 and 2 survive in the ordinary moment, giving
\(W_1(S)\equiv1+s_S+s_S^2-|S|\), since each weight has square 1. The constant equation forces \(c\equiv s_C+s_C^2\in\{0,2\}\bmod3\), in agreement with the earlier canonical mod-three cut. For odd \(A\), \(3\mid K+1\), hence \(s_D\equiv1\). In particular an ordinary smaller terminal requires \(c\equiv2\bmod3\). For even \(A\) with a smaller exceptional terminal, the top equation gives \(W_1(B)\equiv2\bmod3\) at gap two and \(W_1(B)\equiv0\bmod3\) for \(g\ge3\). Consequently \(b\not\equiv0\bmod3\) in the first case and \(b\not\equiv2\bmod3\) in the second.

The same calculation gives \(M\) a divisor in terms of the two moving populations \(k,j\): \(\gcd(k,j)\mid M\), in either orientation. Modulo \(\gcd(k,j)\) both top orders \(k+1,j+3\) reduce to their original orders \(1,3\), so \((F-1)M\equiv0\). If \(k\ne j\), each prime \(p\) dividing their gcd is odd and divides the nonzero even difference \(|k-j|\le g+2\). Thus \(p\le(g+2)/2\le g\), so \(p\mid F\) from a run of \(g\) consecutive integers. It follows that \(F-1\) is a unit modulo the gcd. For \(k=j\) the smaller terminal is ordinary, \(g=2\) and \(k=j=K-1\), already proved above.

In addition, if the smaller side originally has order \(s\in\{1,3\}\), then \(\gcd(K-s,(s)_g)\mid M\). Indeed the top left polynomial is \(M\) modulo \(K-s\), so its gcd with \(F\) divides \(M\). The integer \(K-s\) is odd and \((K)_g\equiv(s)_g\bmod(K-s)\), which identifies this gcd. For example, at any larger gap the smaller ordinary side must have common moment divisible by \(\gcd(K-1,g!)\).

## Independent short check of the opposite order at 32

For smaller exceptional \(K=32\) at gap two the moving counts are \(33,29\) on the ordinary and exceptional sides. The [effective stationary cap](StationarySupportDecision.md) requires \((c+33)(c+32)(c+31)(c+30)<2^{36}\). The largest even \(c\) is 480. The [ordering bound](StationaryCountOrdering.md) and the stationary count comparison require \(c+4\le b\le2c-1\), with both counts even. The least stationary exponent is \(A-1=4\), so the sum of reciprocals on each side is less than \(1/8\). Exactly as in [the order-64 estimate](Order64Exceptional.md), the resulting closed necessary interval is
\[
  1-\frac1{8c}\ \le\ 
       \frac{64(b+3)\cdots(b+31)}{(c+1)\cdots(c+33)}
       \ \le\ \frac1{1-1/[8(b+2)]}.
\]
Among the 28,441 allowed \((c,b)\), only \((328,652)\) meets that interval. Yet \(328\equiv1\bmod3\), violating the constant equation. This closes that orientation at all velocities and heights.

[Exact elementary-moment and cardinality checks](verify-ordinary-terminal-congruences.py) · [Results](ordinary-terminal-congruences-check.json)
