# Factorial moments with arbitrary gaps and minimum exponent 16

For a finite set of positive exponents \(S\), define \(W_d(S)=\sum_{I\subseteq S}d^{\overline{|I|}}2^{\sum_{i\in I}i}\). Suppose \(c=|S|\) and \(n=|T|\) are odd, \(1\le c\le13{,}333{,}335\), and \(3\le n\le13{,}333{,}333\). If \(\min T\ge16\), then \(W_1(S)\ne W_3(T)\). Both exponent sets may have arbitrary gaps and unbounded maxima. In the catalog convention the least exceptional index is at least 15.

The [preceding two-case reduction](https://github.com/tharunekam/math-work/blob/1582da939e6a019ebbf294e6dbfc137cfe1e6c62/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation16Residual.md) handles the larger minima and excludes 1,546 of 1,548 orientations at exact minimum 16. The remaining cardinalities have the following complete search trees.

| Ordinary cardinality | Exceptional cardinality | Maximum width | Last exponent | First replay nodes | Second replay nodes |
|---:|---:|---:|---:|---:|---:|
| 13,260,659 | 305,781 | 738 | 75,774 | 18,869,504 | 18,869,509 |
| 9,201,287 | 450,517 | 1,600 | 75,449 | 40,446,865 | 40,447,059 |

## Sharing prefixes

Suppose a frontier lists possible ordinary and exceptional masks through exponent \(h\). For the next window ending at \(K\le2h+1\), choose \(L\le h\) with \(2L+1\ge K\). Compute the exact modular residues and directed reciprocal enclosures from the [original affine-window proof](https://github.com/tharunekam/math-work/blob/9ce472310cab6bbfabc3c975812311eed0affe12/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation21.md) at \(L\). Possible states with identical ordinary masks through \(L\) share an ordinary computation. The exceptional side is identical. Its terminal factorial order is \(q=n+2\).

Products involving two weights beyond \(L\) vanish modulo \(2^{K+1}\). Write \(u,v\) for the known middle words at exponents \(L+1,\ldots,h\), counting the least exponent as bit zero. With \(A=W_2(S_{\le L})\), \(B=3W_4(T_{\le L})\), and \(c_L=(W_3(T_{\le L})-W_1(S_{\le L}))/2^{L+1}\), the carry at \(h\) is
\[
 (c_L+Bv-Au)/2^{h-L}\pmod{2^{K-h}}.
\]
Test divisibility by \(2^{h-L}\) before division. Both increments are odd. Each subsequent exceptional bit therefore determines its unique matching ordinary bit.

At \(L\), each complete normalized moment equals \(P+ax+\varepsilon\), where \(P\) is its prefix value, \(a\) its nonnegative real slope, \(x\) the sum of all remaining reciprocal weights, and \(0\le\varepsilon\le a/[2^L(2^L-1)]\). The known middle word contributes exactly \(\operatorname{rev}_{h-L}(u)/2^h\) to \(x\), reversing exactly \(h-L\) bits. Add the middle contribution with directed slopes and count its occupied slots. The same nonlinear remainder covers both the middle word and the unknown suffix. Once a side is full, its future linear tail vanishes and the accumulated nonlinear error allowance remains valid.

The engine caps window lengths at 16,384 and takes \(L=\min(h,\lceil(K+64)/2\rceil)\). In a separate check from \(h=52{,}500\) to \(K=60{,}000\) the two orientations had 124 and 311 candidate pairs, yet only one and three different ordinary prefixes through \(L=30{,}032\). The exceptional counts were also one and three. The engine reproduced the previously recorded 43 and 261 survivors at 60,000.

## Exact arithmetic inside a short block

Each inner block has at most 26 bits. Use \(S^-,S^+,T^-,T^+\) for the directed slopes in the outer window’s integer scale. At any position \(i\), a completion’s signed ordinary-minus-exceptional prefix value, including its particular nonlinear remainder, must be in \([-S^+2^{-i},T^+2^{-i}]\). Replace a side’s bound by zero when its remaining capacity is zero. Intersecting with this necessary interval preserves the same witness throughout a block: its nonlinear remainder is fixed for that completion.

For a block ending at \(e\), take temporary units \(2^d\) times larger, where
\[
 d=\max(0,\max(\operatorname{bitlen}S^+,\operatorname{bitlen}T^+)-e-19).
\]
Round each lower endpoint down and each upper endpoint up, including the necessary tail interval. Clip before converting the endpoints to native integers. The clipped starting magnitudes are at most \(2^{45}+1\). All additions from one side inside a block sum to at most its starting tail plus 26 rounding units. The local interval arithmetic therefore stays below \(2^{47}\) in magnitude and is exact in binary64. Only the parity of the small carry uses a bitwise operation. The full carry arithmetic uses arbitrary-precision integers.

At block end, recompute in the original units. If \([l,r]\) is the incoming full interval and \(s,t\) are the selected words of width \(b\), the lower endpoint becomes
\[
 l+\lfloor S^-\operatorname{rev}_b(s)/2^e\rfloor-
     \lceil T^+\operatorname{rev}_b(t)/2^e\rceil.
\]
For the upper endpoint use \(r\), \(S^+\) with ceiling, and \(T^-\) with floor. The updated full carry is \((c+Bt-As)/2^b\), after checking divisibility. Coarse comparisons may retain additional branches within the block. They cannot discard an actual equality or accumulate rounding uncertainty between blocks.

## Reproduction

The first replay used 160,000-bit factorial heads, a window guard of 24, 115 extra reciprocal bits, and a height budget of 130,000. The second independently regenerated 117,000-bit heads and used a guard of 37, 161 extra bits, and a budget of 103,000. The two runs tested 59,316,369 and 59,316,568 prefixes. Each began with a single pair of singleton supports at exponent 16 and exhausted every continuation before reaching its budget. The verifier compares each stage’s counts and enclosures’ input heads against the certified factorial grid.

~~~sh
node verify_weighted_16_final.cjs --second-precision
~~~

This is a computational proof with a reproducible exact-arithmetic certificate. The catalog statement permits arbitrarily large cardinalities, and its predecessor reduction is credited to @kamijyojapan. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
