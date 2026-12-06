# Factorial moments with arbitrary exponent gaps and minimum exponent 19

For a finite set of positive exponents \(S\), let \(W_d(S)=\sum_{I\subseteq S}d^{\overline{|I|}}2^{\sum_{i\in I}i}\). Suppose the ordinary cardinality \(c=|S|\) and exceptional cardinality \(n=|T|\) are odd, with \(1\le c\le13{,}333{,}335\) and \(3\le n\le13{,}333{,}333\). If \(\min T\ge19\), then \(W_1(S)\ne W_3(T)\). The gaps and the largest exponents in both sets are unrestricted. In the catalog’s zero-based indexing the least exceptional index is at least 18.

The [preceding threshold](https://github.com/tharunekam/math-work/blob/c7a428614cb7d4d703ee6ce7f58823b0e9b1ff7a/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation20.md) settles \(\min T\ge20\). For exact minimum 19, the valuation of each moment minus one forces \(\min S=19\). The canonical cardinality results exclude \(c\equiv1\pmod3\) and \(c=n+2\). A directed 61-bit scan of all 6,666,667 odd factorial orders from 3 through 13,333,335 retained 620 smaller orders for a neighborhood search. It found 740 candidate larger-order pairs across the relevant exponents, including 131 unordered pairs at exponent 19. Assignment to ordinary and exceptional terminal orders, with both cardinality exclusions, gave 167 orientations. The exceptional terminal order is \(n+2\).

Each orientation uses the [affine-window proof and integer implementation](https://github.com/tharunekam/math-work/blob/9ce472310cab6bbfabc3c975812311eed0affe12/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation21.md). After checking all exponents through \(h\), a window ending at \(K\le2h+1\) sees at most one new factor in each term modulo \(2^{K+1}\). Choosing an exceptional bit determines the ordinary bit from the exact carry. Independently, if the remaining reciprocal weights have sum \(x\), the complete normalized moment lies between \(P+Ax\) and \(P+Ax+A/(2^h(2^h-1))\), where \(P\) and \(A\) are the prefix value and its linear coefficient. Branches disappear only when the cardinality is impossible or the directed intervals separate. An empty frontier rules out all subsequent exponents.

The two replays tested 7,881,573 and 7,882,072 prefixes. Both independently computed the factorial heads, used different window boundaries and reciprocal precisions, and closed every orientation at the same individual exponent. The maximum frontier width was 312 in the first run and 312 in the second. The last closure occurred at exponent 70,385 for cardinalities \((c,n)=(35,139, 6,357,541)\).

| Ordinary cardinality | Exceptional cardinality | Peak width, first replay | Last exponent |
|---:|---:|---:|---:|
| 35,139 | 6,357,541 | 312 | 70,385 |
| 8,403,401 | 21,183 | 12 | 12,711 |
| 1,133,319 | 7,871 | 32 | 10,700 |
| 4,991 | 3,496,605 | 10 | 10,136 |
| 3,496,607 | 4,989 | 10 | 10,044 |

In the first pass, 166 cases closed with 61,000-bit factorial heads, a window guard of 24, 115 extra reciprocal bits, and a height budget of 58,000. The other case had 37 prefixes at 58,000. Recomputing it with 180,000-bit heads and a budget of 170,000 exhausted it in the window beginning at 57,368. The second pass used 81,000-bit heads, a guard of 37, 161 extra bits, and a budget of 77,000 across all 167 orientations. The replay rejects any surviving frontier at the budget.

From this directory, run both partitions with

~~~sh
node verify_weighted_19.cjs --second-precision
~~~

The JSON contains the complete factorial neighborhoods, precision settings, and prefix counts at every window boundary. The calculation establishes this finite-cardinality theorem at arbitrary exponents. The registered statement allows arbitrarily large cardinalities. The predecessor reduction is credited to @kamijyojapan. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
