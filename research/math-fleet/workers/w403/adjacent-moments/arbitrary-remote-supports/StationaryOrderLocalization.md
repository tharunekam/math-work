# A single stationary set determines its terminal order

In a positive affine collision in @kamijyojapan's registered adjacent-support problem, let \(g=Q-K>0,\ K=2^A,\ s=\nu_2(g),\ h=\lfloor\log_2(g-1)\rfloor\), where the [moving-order theorem](MovingOrderBand.md) ensures \(g\) is even and \(K>g\). Let \(D,E\) be the stationary supports on the smaller and larger terminal sides. Put \(F=\operatorname{oddpart}((g-1)!)\). The following formula uses only the gap and the larger-terminal stationary set:
\[
                 A=h+\nu_2\big(F W_g(E)-1\big).
\]
In particular no two lower orders for a fixed gap can share that set, even with different orientations, moving speeds and smaller-terminal supports.

Indeed the exact top equation is \(W_K(D)=f_A W_{K+g}(E)\), where \(f_A/F=\prod_{i=1}^{g-1}(1+K/i)\). The term with \(i=2^h\) is the unique correction of least valuation \(A-h\). This follows since \(2^h\le g-1<2^{h+1}\) and \(A>h\). Every product of at least two corrections has higher valuation. As \(F\) is odd, \(\nu_2(f_A-F)=A-h\). On positive-exponent stationary masks, \(W_K(D)\equiv1\bmod 2^{A+1}\) and \(W_{K+g}(E)\equiv W_g(E)\bmod2^{A+1}\) because the rising factorials are integer polynomials in their starting order, and every nonempty subset has even product. Finally \(W_g(E)\) is odd. Subtraction in the top equality yields the formula, including the fact that its inner argument is nonzero.

Every \(W_g(E)\) is one modulo \(2^{s+1}\). If \(F\not\equiv1\bmod2^{s+1}\), the gap can therefore occur at **only the explicit order** \(A=h+\nu_2(F-1)\). If \(F\equiv1\bmod2^{s+1}\), every possible order has \(A\ge h+s+1\). For two candidate orders \(A_1<A_2\), subtraction of the two exact valuations gives
\[
 \min(E_1\mathbin{\triangle}E_2)=A_1-h-s.
\]
Here the valuation of the difference between two \(W_g\) masks is the first differing exponent plus \(s\). The least difference is a single insertion of valuation \(s+e\); higher insertions have higher valuation. When the two candidates have the same orientation, the constant \(W_1(C)=W_3(B)\) equation gives exactly this same first differing exponent for the opposite two stationary masks.

## Fixed gap and growing orders

Suppose \(F\equiv1\bmod2^{s+1}\). There is a unique positive-exponent dyadic mask \(E_\infty\) satisfying \(F W_g(E_\infty)=1\) in the dyadic integers. Each next bit follows by the same odd-coefficient lifting, and the moments on infinite masks are defined by compatible finite prefixes. Every admissible \(E\) first differs from \(E_\infty\) at exactly \(A-h-s\). For \(g=2\), the limit mask is empty, so the least stationary exponent is \(A-1\). For \(g>2\), \(F>1\) and no finite limit mask is possible by integer positivity.

Write \(S_t\) for the sum of the first \(t\) occupied limit exponents and \(P_t\) for their set. The next exponent \(e\) is \(\nu_2(FW_g(P_t)-1)-s\). Since all its weights are positive and distinct,
\[
 FW_g(P_t)\le F(g+t)^t\, 2^{S_t}\prod_{j\ge1}(1+2^{-j})<3F(g+t)^t2^{S_t}.
\]
It follows that \(S_{t+1}\le2 S_t+\log_2 F+2+t\log_2 g+t^2\). Summing with geometric weights, whose first two moments here are one and three, gives \(S_t\le 2^t C_g\), \(C_g=\log_2 F+\log_2g+5\). If \(E\) has \(t\) marks, all the limit's occupied exponents strictly below its departure position \(A-h-s\) are among them. The \((t+1)\)-st occupied limit exponent is at least \(A-h-s\). Hence, whenever \(A>h+s\),
\[
 |E|\ge\log_2((A-h-s)/C_g)-1 .
\]
The comparison \(c\le2b+5,\ b\le2c-1\) also makes the other stationary count grow. Thus for **each fixed gap \(g>2\)** both stationary counts tend at least as a constant multiple of \(\log A\) along any unbounded sequence of orders. For an unstable gap the sequence was already excluded by the one-order formula.

## Exact refinement through odd part 65,535

For \(g=2^s u,\ s\ge2\) the already tabulated \(F\bmod2^{s+1}\) equals \(L(u)\bmod2^{s+1}\). If \(b\) is its first unstable bit precision, each exceptional case \(s\ge b-1\) therefore has \(A=s+\lceil\log_2u\rceil+b-2\). The global modulo-32 test in [DyadicGapKernels.md](DyadicGapKernels.md) removes one earlier candidate. At the unique order for every other exceptional case use
\[
 d\log_2(e\,q(q-1)/(8d))<q+A+1
\]
from [the mass estimate](StationaryMassAndGap.md), with \((q,d)=(K-1,g-2)\) or \((K-3,g+2)\) as appropriate. The programs use the rational \(271828/100000<e\), certified for instance by the sum of reciprocals of factorials through degree nine. They round down 32 times the logarithm by an exact power comparison, preserving both orientations whenever either is possible.

This discards a further 363 pairs from [the 35,248 original candidates](OddGapParts65535.md), leaving **34,884 necessary pairs**. They include 2,320 exceptional pairs, each with just one possible lower order. There are 32,564 retained scales in the limiting class (including the \(s=1\) positive cases). The case list is necessary for affine families only. The unrestricted registered residuals remain open.

[JavaScript identity tests and sieve](verify-stationary-localization.cjs) · [Independent arithmetic replay](verify-stationary-localization.py) · [Both output digests](stationary-localization-check.json)
