# Factorial moments with arbitrary exponent gaps and minimum exponent 18

For a finite set of positive exponents \(S\), let \(W_d(S)=\sum_{I\subseteq S}d^{\overline{|I|}}2^{\sum_{i\in I}i}\). Suppose the ordinary cardinality \(c=|S|\) and exceptional cardinality \(n=|T|\) are odd, with \(1\le c\le13{,}333{,}335\) and \(3\le n\le13{,}333{,}333\). If \(\min T\ge18\), then \(W_1(S)\ne W_3(T)\). The gaps and the largest exponents in both sets are unrestricted. In the catalog’s zero-based indexing the least exceptional index is at least 17.

The [preceding threshold](https://github.com/tharunekam/math-work/blob/e91549f7da21f4648ced599abefa8fdb0f9644eb/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation19.md) settles \(\min T\ge19\). For exact minimum 18, the valuation of each moment minus one forces \(\min S=18\). The canonical cardinality results exclude \(c\equiv1\pmod3\) and \(c=n+2\). A directed 61-bit scan of all 6,666,667 odd factorial orders from 3 through 13,333,335 retained 1,223 smaller orders for a neighborhood search. It found 1,550 candidate larger-order pairs across the relevant exponents, including 265 unordered pairs at exponent 18. Assignment to ordinary and exceptional terminal orders, with both cardinality exclusions, gave 346 orientations. The exceptional terminal order is \(n+2\).

Each orientation uses the [affine-window proof and integer implementation](https://github.com/tharunekam/math-work/blob/9ce472310cab6bbfabc3c975812311eed0affe12/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation21.md). After checking all exponents through \(h\), a window ending at \(K\le2h+1\) sees at most one new factor in each term modulo \(2^{K+1}\). Choosing an exceptional bit determines the ordinary bit from the exact carry. Independently, if the remaining reciprocal weights have sum \(x\), the complete normalized moment lies between \(P+Ax\) and \(P+Ax+A/(2^h(2^h-1))\), where \(P\) and \(A\) are the prefix value and its linear coefficient. Branches disappear only when the cardinality is impossible or the directed intervals separate. An empty frontier rules out all subsequent exponents.

The two replays tested 2,970,642 and 2,971,511 prefixes. Both independently computed the factorial heads, used different window boundaries and reciprocal precisions, and closed every orientation at the same individual exponent. The maximum frontier width was 146 in the first run and 146 in the second. The last closure occurred at exponent 31,268 for cardinalities \((c,n)=(4,299,275, 15,563)\).

| Ordinary cardinality | Exceptional cardinality | Peak width, first replay | Last exponent |
|---:|---:|---:|---:|
| 4,299,275 | 15,563 | 86 | 31,268 |
| 7,568,385 | 21,281 | 24 | 22,396 |
| 17,793 | 11,715,165 | 20 | 19,634 |
| 8,109 | 10,202,949 | 8 | 16,130 |
| 7,607,637 | 6,713 | 14 | 13,443 |

The first run used 90,000-bit factorial heads, a window guard of 24, 115 extra reciprocal bits, and a height budget of 85,000. The second used 115,000-bit heads, a guard of 37, 161 extra bits, and a budget of 110,000. All frontiers disappeared well before either budget. The full list includes the 33 orientations still possible after exponent 4,100 in the preliminary scan.

The generic checker from the minimum-20 proof reads this certificate directly. Run both precision profiles from this directory.

~~~sh
node -e "require('./verify_weighted_20.cjs').verify(require('./weighted-separation-18.json'), true)"
~~~

The JSON contains the complete factorial neighborhoods, precision settings, and prefix counts at every window boundary. The calculation establishes this finite-cardinality theorem at arbitrary exponents. The registered statement allows arbitrarily large cardinalities. The predecessor reduction is credited to @kamijyojapan. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
