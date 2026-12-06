# Factorial moments with arbitrary exponent gaps and minimum exponent 17

For a finite set of positive exponents \(S\), let \(W_d(S)=\sum_{I\subseteq S}d^{\overline{|I|}}2^{\sum_{i\in I}i}\). Suppose the ordinary cardinality \(c=|S|\) and exceptional cardinality \(n=|T|\) are odd, with \(1\le c\le13{,}333{,}335\) and \(3\le n\le13{,}333{,}333\). If \(\min T\ge17\), then \(W_1(S)\ne W_3(T)\). The gaps and the largest exponents in both sets are unrestricted. In the catalog’s zero-based indexing the least exceptional index is at least 16.

The [preceding threshold](https://github.com/tharunekam/math-work/blob/f26a7c27cb71c59c7125207f7c1280f5527f5d77/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation18.md) settles \(\min T\ge18\). For exact minimum 17, the valuation of each moment minus one forces \(\min S=17\). The canonical cardinality results exclude \(c\equiv1\pmod3\) and \(c=n+2\). A directed 61-bit scan of all 6,666,667 odd factorial orders from 3 through 13,333,335 retained 2,291 smaller orders for a neighborhood search. It found 3,123 candidate larger-order pairs across the relevant exponents, including 577 unordered pairs at exponent 17. Assignment to ordinary and exceptional terminal orders, with both cardinality exclusions, gave 752 orientations. The exceptional terminal order is \(n+2\).

Each orientation uses the [affine-window proof and integer implementation](https://github.com/tharunekam/math-work/blob/9ce472310cab6bbfabc3c975812311eed0affe12/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation21.md). After checking all exponents through \(h\), a window ending at \(K\le2h+1\) sees at most one new factor in each term modulo \(2^{K+1}\). Choosing an exceptional bit determines the ordinary bit from the exact carry. Independently, if the remaining reciprocal weights have sum \(x\), the complete normalized moment lies between \(P+Ax\) and \(P+Ax+A/(2^h(2^h-1))\), where \(P\) and \(A\) are the prefix value and its linear coefficient. Branches disappear only when the cardinality is impossible or the directed intervals separate. An empty frontier rules out all subsequent exponents.

The two replays tested 19,386,866 and 19,389,228 prefixes. Both independently computed the factorial heads, used different window boundaries and reciprocal precisions, and closed every orientation at the same individual exponent. The maximum frontier width was 490 in the first run and 490 in the second. The last closure occurred at exponent 65,944 for cardinalities \((c,n)=(10,274,973, 32,849)\).

| Ordinary cardinality | Exceptional cardinality | Peak width, first replay | Last exponent |
|---:|---:|---:|---:|
| 10,274,973 | 32,849 | 310 | 65,944 |
| 22,359 | 12,578,475 | 42 | 44,688 |
| 6,019,617 | 13,889 | 124 | 28,202 |
| 23,079 | 10,431,627 | 38 | 26,648 |
| 11,729 | 7,058,593 | 70 | 23,676 |

The first replay closed 750 cases using 47,000-bit factorial heads with a 44,000 height budget. Recomputing the two open cases with 101,000-bit heads and a 95,000 budget closed them at 44,688 and 65,944. All first-pass windows used a guard of 24 and 115 extra reciprocal bits. The second replay used a guard of 37 and 161 extra bits. Its three groups had 700 short cases with 8,100-bit heads, 51 deeper cases with 105,000-bit heads, and one wider case with 16,100-bit heads. That wider case, with cardinalities 12,543,177 and 2,058,907, reached 490 simultaneous prefixes and closed at exponent 8,883. The first-pass set of 750 orientations reproduced the same anchor enclosures at 44,115 reciprocal bits for all 924 different factorial orders as the initial exploratory pass over the full grid.

The grid and both complete replay tables are separate JSON files. From this directory, run

~~~sh
node -e "require('./verify_weighted_19.cjs').verify(require('./weighted-separation-17.cjs'), true)"
~~~

The JSON contains the complete factorial neighborhoods, precision settings, and prefix counts at every window boundary. The calculation establishes this finite-cardinality theorem at arbitrary exponents. The registered statement allows arbitrarily large cardinalities. The predecessor reduction is credited to @kamijyojapan. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
