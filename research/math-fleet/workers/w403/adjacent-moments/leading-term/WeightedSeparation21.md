# Arbitrary exponent gaps with minimum exponent 21

Let \(S,T\) be finite sets of positive integer weight exponents, of odd cardinalities \(c,n\). If \(1\le c\le13{,}333{,}335\), \(3\le n\le13{,}333{,}333\), and \(\min T\ge21\), then \(W_1(S)\ne W_3(T)\). Either set can contain arbitrarily large exponents, and no adjacency hypothesis is required. Here the weight at exponent \(i\) is \(2^i\), and \(W_d\) sums the weight products over all subsets, multiplied by the rising factorial starting at \(d\) of the subset size. Original catalog indices are one less than the exponents.

The previously completed theorem handles \(\min T\ge22\). The new computation treats the single remaining minimum \(R=21\). Equality forces the least ordinary exponent to equal \(R\). The canonical cardinality exclusions handle \(c\equiv1\bmod3\) and \(c=n+2\). The existing 61-bit factorial grid covers all 6,666,667 odd terminal orders from 3 through 13,333,335. At 21 the outward normalized-factor bounds select 177 smaller orders requiring local searches, which yield 183 pairs with larger order. Exactly 31 unordered pairs survive at this exponent and 36 orientations survive the cardinality tests. The new verifier regenerates those sets and checks each fine factorial head against its original grid enclosure. [Prior threshold 22](https://github.com/tharunekam/math-work/blob/31d1b40d3a776870e6ca8684bc0a88f558eb6e93/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation22.md) · [Factorial comparison and previous credits](https://github.com/tharunekam/math-work/blob/31d1b40d3a776870e6ca8684bc0a88f558eb6e93/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation.md)

## One affine congruence for many successive bits

Anchor at an exponent \(h\) with both prefixes specified through \(h\). Choose a new endpoint \(K\le2h+1\). Write the sum of the new ordinary weights through \(K\) as \(2^{h+1}X\), and the corresponding exceptional sum as \(2^{h+1}Y\). If \(S_0,T_0\) are the original prefixes, then
\[
 W_1(S_0)+2^{h+1}W_2(S_0)X
 \equiv W_3(T_0)+2^{h+1}\,3W_4(T_0)Y
 \pmod {2^{K+1}}. \tag{1}
\]
Indeed two new factors have total exponent at least \(2h+2\). The coefficient on a single new factor is the shifted rising-factorial moment, multiplied by its initial row parameter. Terms above \(K\) vanish in this modulus.

Set \(A=W_2(S_0)\), \(B=3W_4(T_0)\), and \(u=(W_3(T_0)-W_1(S_0))/2^{h+1}\) modulo \(2^{K-h}\). Both multipliers are odd. Choosing the next exceptional bit \(t\in\{0,1\}\) forces the ordinary bit \(s=(u+t)\bmod2\), and the new carry is \((u+Bt-As)/2\). This handles all bits through \(K\) with the same two multipliers. Under equality one of the retained branches must realize each successive bit.

## Normalized reciprocal bounds on the same window

Let \(v\) denote a row's terminal factorial order, which is \(c\) on the ordinary side and \(n+2\) on the exceptional side. In the relevant common dyadic period let \(f\) be the normalized factorial head. For the prefix reciprocal weights let \(e_j\) denote the elementary symmetric polynomials and let \((v)_j=v(v-1)\cdots(v-j+1)\). The normalized prefix and its first derivative with respect to adding a reciprocal weight are
\[
 P=f\sum_j \frac{e_j}{(v)_j},\qquad
 A=f\sum_j\frac{e_j}{(v)_j(v-j)} .
\]
The second expression is needed only when there is room for a new mark. For the reciprocal sum \(x\) of *all* future marks, \(0\le x<2^{-h}\). The complete normalized value belongs to
\[
 \left[P+Ax,\quad P+Ax+\frac{A}{2^h(2^h-1)}\right]. \tag{2}
\]
Terms with one future factor give \(Ax\) exactly. Each coefficient for two or more future factors is bounded by the coefficient for one, because the extra falling factors in its denominator are positive integers. The remaining elementary symmetric sums are bounded by \(\sum_{j\ge2}x^j=x^2/(1-x)\). A row already at full cardinality has no future contribution.

At any intermediate exponent \(i\) in the window, the chosen bits provide their linear contributions \(A2^{-e}\) on each side. The unknown linear tail is between zero and \(A2^{-i}\), with upper bound zero when that row is full. The unknown nonlinear tail from the original anchor stays inside the single remainder in (2). If the two complete-value enclosures are disjoint, discard that prefix. Otherwise test both choices from (1). Rebuild the coefficients at the next anchor from the specific surviving supports. Reading the marks largest first keeps both truncated coefficient lists short during this rebuild.

The implementation uses directed integer bounds. For a window ending at \(K\) it retains \(K+u\) fractional bits, with \(u=115\) or \(161\) in the two replays. A factorial head rounded to this scale has width at most two units, checked explicitly. The ratio between consecutive normalized reciprocal-degree terms is at most \(2^{1-R}/v\). Truncating at \(\lceil(K+u+4)/(R+\lfloor\log_2 v\rfloor-1)\rceil\), capped at the row capacity, loses less than one scaled unit since the normalized factorial head is below two. Each retained insertion has at most one downward rounding unit per coefficient, and later insertions amplify the total by at most \(\prod(1+2^{-e})<3\). With \(J\) the degree cutoff, \(3(K+1)(J+1)+16\) units cover the accumulated losses and initial factorial enclosure. The slope sum uses the same loss budget because each further divisor \(v-j\) is at least one. All slope divisions, linear increments, and the nonlinear remainder are rounded outward. Positive moment coefficients modulo \(2^{K+1}\) are kept exactly through every degree \(j\) with \(jR+j(j-1)/2<K+1\). These decisions are conservative for every branch.

## Complete replay

The two calculations use independent factorial enclosures at 48,000 and 55,500 fractional bits. They also change the reciprocal precision and the anchor schedules. Every orientation closes at the same individual exponent in both replays. The first tested 415,146 prefixes and the second 415,243, including rechecks at anchor boundaries. The peak width over every tree was 50. Twenty-eight orientations closed by exponent 1,750. The rest are listed here with **exceptional cardinality**, two less than its terminal factorial order.

| Ordinary cardinality | Exceptional cardinality | Peak width | Last exponent |
|---:|---:|---:|---:|
| 1,155 | 1,133,845 | 2 | 2,309 |
| 1,133,847 | 1,153 | 6 | 2,339 |
| 2,249 | 7,505,025 | 4 | 4,536 |
| 7,505,027 | 2,247 | 2 | 4,409 |
| 11,082,779 | 7,499 | 4 | 3,591 |
| 27,129 | 7,131,245 | 18 | 6,585 |
| 10,238,127 | 68,035 | 50 | 20,622 |
| 119,639 | 12,626,569 | 14 | 1,808 |

For the last outstanding orientation the first schedule had one live prefix at 20,504 and discarded every continuation by 20,622. The height budgets of 45,000 and 54,000 bound the computation only; the program rejects any nonempty final frontier.

~~~sh
node verify_weighted_21.cjs --second-precision
~~~

The JSON records every original factorial neighborhood and each window of all 36 trees at both precisions. This is a finite arithmetic certificate for the stated mathematical theorem. The unrestricted registered H1 remains open. [Registered statement by @kamijyojapan](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
