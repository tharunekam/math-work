# Spacing of the lower orders at a fixed terminal gap

Consider the positive affine collision families in @kamijyojapan's registered odd-cardinality adjacent-support problem. Let the moving terminal orders be \(K=2^A\) and \(K+g\), with fixed even \(g\ge20\). Write \(t,v\) for the stationary counts on the smaller and larger terminal sides. Fix the orientation and \(r=t-v\). Put \((a,b)=(0,2)\) if the smaller side is ordinary and \((2,0)\) otherwise. Define
\[
 d=r+a-b,\qquad \sigma=g+a-b-1,\qquad \ell=r-g=d-\sigma-1.
\]
The [cardinality ordering](StationaryCountOrdering.md), with @YizhiJiao's prior exact cardinality exclusion, gives \(r\ge g+2\). Thus \(d\) is even, \(\sigma\) is odd and \(\ell\ge2\).

For every fixed choice of these parameters with \(d\le3\sigma\), or with the odd part of \(d\) dividing \(\sigma+1\), the number of possible lower orders \(K\le Y\) is \(o(\log\log Y)\) as \(Y\to\infty\). The same holds for all fixed even gaps \(20\le g\le256\) and \(d\le10\sigma\). Thus outside a set of this size for each such gap and orientation, every family in that range of orders must have \(t-v>10\sigma-a+b\). The estimates allow arbitrary mark exponents and arbitrary positive affine speeds. Neither this theorem nor its exact finite tests exclude isolated collisions, or prove the entire registered split. The implied order threshold is ineffective.

## Centered expansion including the stationary masses

Let \(V=\nu_2((g-1)!)\), \(H=V+a-1\), and \(m=v+b+(d+1)/2\), a half-integer. We have \(0<H<\sigma\): use \(V=g-1-\operatorname{popcount}(g-1)\) and \(\operatorname{popcount}(g-1)\ge2\). The [order localization](StationaryOrderLocalization.md) already makes the lower order unique when \(F=\operatorname{oddpart}((g-1)!)\) differs from 1 modulo \(2^{1+\nu_2(g)}\). In the other cases, as \(A\to\infty\) each stationary set agrees through exponent \(A-O_g(1)\) with its respective fixed limiting mask \(D_\infty,E_\infty\) on the smaller and larger sides. The first is determined from the second by the constant moment equation. Define
\[
 U=\sum_{e\in D_\infty}2^{-e}-\sum_{e\in E_\infty}2^{-e}.
\]
Both masks are nonempty. Indeed \(FW_g(E_\infty)=1\) dyadically, with \(F>1\), and any nonempty mask has a positive first bit which distinguishes its odd-order moment from the empty moment. Thus \(|U|<1\). The two actual sums differ from their limits by \(O_g(1/K)\).

Write \(P_j(x)=\prod_{i=1}^j(x+i-(j+1)/2)\). Use the exact factorial ratio of [StationaryCountGrowth.md](StationaryCountGrowth.md), with its smaller-side stationary denominator \((t+a)!/(v+b)!\). The numerator rising over the moving orders has \(\ell\) terms centered at \(K+m+(g-4)/2\). Consequently
\[
 T=2^H K\frac{P_\ell(K+m+(g-4)/2)}{P_d(m)}
   =1+U/m+O_{g,d}(m^{-2}+K^{-1}).
\]
For the final estimate, the positive moment divided by its top monomial has complementary linear term \(u/(o+s-1)\) at order \(o\), cardinality \(s\) and reciprocal mass \(u\le1\). Its higher terms are \(O((o+s-1)^{-2})\) as the terminal order or size grows, by the geometric bound already proved in [Order64Exceptional.md](Order64Exceptional.md). In the quotient \(T=Y_E/Y_D\) each top moment contributes \(O(1/K)\); the bottom moments on the smaller/larger sides contribute \(+u_D/m\) and \(-u_E/m\). The stationary counts grow by the previously established count bounds. The centered leading powers give \(m\asymp K^{1-\sigma/d}=o(K)\): if \(m\ge K\), bounded \(T\) would give \(m^{\sigma+1}=O(K)\), and otherwise the consequence follows by substitution.

Let \(z=2^{H/d}K^{-\sigma/d}\) and let \(u=z(1+u)^{\ell/d}\) near zero. With \(w=m/K\), the centered ratio and \(P_j(x)=x^j(1+O_j(x^{-2}))\) give
\[
 w(1+w)^{-\ell/d}
   =z\left(1-\frac{U}{dm}+O_{g,d}(m^{-2}+K^{-1})\right).
\]
Apply the analytic inverse, whose derivative equals \(1+O(z)\) here. Since \(Kz/m=1+O_{g,d}(z+m^{-1})\), this gives
\[
 m=K u(z)-U/d+O_{g,d}(1/m+m/K).
\]
Lagrange inversion gives \(u(z)=\sum_{j\ge1}c_jz^j\), with \(c_j=\binom{j\ell/d}{j-1}/j\). Fix a residue \(q=A\bmod d\) and put \(X=2^{(A-q)/d}\). Keeping \(j\le\lfloor d/\sigma\rfloor\) gives a real algebraic-coefficient polynomial \(P_q(X)\) satisfying
\[
 m=P_q(X)-U/d+O_{g,d}(X^{-\eta}),\qquad \eta>0 .
\]
Indeed the exponents of \(X\) are \(d-j\sigma\), the discarded first exponent is negative, and both previous errors decay as powers of \(X\).

## Irrational leading coefficient

The leading coefficient of \(P_q\) is rational exactly when \(d\mid H-\sigma q\). Call such a residue rational. For every other residue and every fixed \(C>1\), only finitely many distinct pairs of allowed orders within that residue have \(A<A'\le CA\). No algebraicity of \(U\) is assumed.

Suppose there are infinitely many pairs. First, if the exponent difference \((A'-A)/d\) is constant \(s>0\) along a subsequence, the integer \(m'-m\) approximates \(P_q(2^sX)-P_q(X)\) with error \(O(X^{-\eta})\). The power-sum lemma in [GapTwoStationaryGrowth.md](GapTwoStationaryGrowth.md) forces its irrational leading coefficient to be rational, a contradiction.

Otherwise pass to a subsequence on which \((A'-A)/d\to\infty\). Subtract the two approximations, eliminating \(U\). The integer \(Z=m'-m\) is a fixed algebraic linear combination of finitely many integer powers of 2 to error \(O(X^{-\eta})\). After further subselection, every difference of the integer exponents is constant or tends to positive or negative infinity. Group powers at bounded exponent distances, absorbing fixed dyadic factors into the coefficients. Keep one growing representative per group and include the coordinate 1. The unique largest original term is the leading term at \(X'\). Its ratio to every other term tends to infinity, so its algebraic coefficient remains irrational. Apply Schlickewei's Subspace Theorem, using the small linear form and the other coordinate forms at infinity, and all coordinate forms at 2. The product is \(O(X^{-\eta})\): the powers of 2 cancel and \(|Z|_2\le1\). The vector contains 1 and its height is \(O(X^{O_{g,d,C}(1)})\). An infinite subsequence lies in a rational hyperplane. Its coefficient of \(Z\) cannot vanish, since the remaining representatives, including 1, are asymptotically separated in magnitude. Dividing by the largest power forces its irrational coefficient to be rational. This proves the assertion. [Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

In each such residue the successive allowed \(A\)'s therefore have ratios tending to infinity if there are infinitely many. There are \(o(\log A_{\max})\) of them up to \(A_{\max}\): the mean of the successive log-ratios tends to infinity. A finite union of residues has the same count bound.

## Rational residues and an exact real test

A rational residue makes every retained coefficient rational since each has factor \(2^{q+j(H-\sigma q)/d}\). No constant term occurs: \(\sigma\mid d\) would give \(\sigma\mid H\), contrary to \(0<H<\sigma\). Let \(L\) be the odd part of the least common multiple of the denominators of the retained \(c_j\). For large \(X\), every positive power of \(X\) absorbs any fixed dyadic denominator. Thus \(LP_q(X)\) is an integer, while \(m\) is half-integral. An unbounded sequence in this residue requires
\[
                L(1/2+U/d)\in\mathbb Z .
\]
When \(L\le d/2\) this is impossible: \(L/2\) is half-integral and \(|LU/d|<1/2\). For \(d\le3\sigma\), a rational residue has at most the terms \(c_1=1,c_2=\ell/d\); the resulting odd \(L\) divides \(d/2\). Whenever \(\operatorname{oddpart}(d)\mid\sigma+1\), the fraction \(\ell/d=(d-\sigma-1)/d\) belongs to \(\mathbb Z[1/2]\). Its binomial series also has coefficients there: at any odd prime approximate that exponent by nonnegative integers in the prime-adic integers, and use continuity of each fixed binomial polynomial. Recursively inverting \(u=z(1+u)^{\ell/d}\) preserves that ring. Hence \(L=1\).

For the stated finite grid, compute each limiting mask through 192 bits and enclose \(U\) by that reciprocal-bit difference with error at most \(2^{-192}\). Test the displayed integer condition with closed endpoints. Across 119 even gaps, 71 unstable gaps already allow at most one order each. The 48 stable gaps give 56,094 oriented even values of \(d\) in the range. Of those, 8,580 have no rational residue, 11,700 are excluded there by \(2L\le d\), and for the remaining 35,814 the limiting-mask interval excludes an integer. Two independent implementations gave the same class for every row. For each fixed gap and orientation the finite union over the tested count differences gives the stated bound on the possible orders.

[Python recurrence and interval test](verify-fixed-gap-spacing.py) · [Independent elementary-symmetric reconstruction](verify-fixed-gap-spacing.cjs) · [Checks and SHA-256 of all 56,094 rows](fixed-gap-spacing-check.json)
