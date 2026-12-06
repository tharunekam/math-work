# Arbitrary exponent gaps with minimum exponent 20

For finite sets of positive exponents \(S,T\), write \(W_d\) for the subset-product moment with rising-factorial coefficients starting at \(d\). Suppose \(c=|S|\) and \(n=|T|\) are odd, with \(1\le c\le13{,}333{,}335\) and \(3\le n\le13{,}333{,}333\). If \(\min T\ge20\), then \(W_1(S)\ne W_3(T)\). Both sets have unrestricted gaps and maximum exponents. In the catalog convention the condition on \(T\) means its least zero-based index is at least 19.

The earlier theorem proves this for minima at least 21. At exact minimum 20, equality would force the ordinary minimum to be 20 as well. The canonical cardinality theorems exclude \(c\equiv1\bmod3\) and \(c=n+2\). The 61-bit grid uses all 6,666,667 relevant odd factorial orders. The weighted comparison selects 336 smaller orders for neighborhood searches. These yield 380 larger-order pairs, of which 68 unordered pairs retain the exponent 20. Checking both orientations and applying the cardinality exclusions leaves exactly 93. [Prior threshold and affine-window proof](https://github.com/tharunekam/math-work/blob/9ce472310cab6bbfabc3c975812311eed0affe12/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation21.md)

For each orientation the verifier advances from a known prefix through a window whose endpoint \(K\) satisfies \(K\le2h+1\), with \(h\) the last known exponent. The exact low-digit relation is affine throughout that window, since any two new weights have combined exponent at least \(2h+2\). The independent real interval uses the prefix reciprocal sum \(P\), its linear coefficient \(A\), and all future reciprocal weights of sum \(x\). The complete normalized moment lies in
\[
 [P+Ax,\ P+Ax+A/(2^h(2^h-1))].
\]
These comparisons retain both possibilities for each exceptional bit whenever either might extend to equality. Their derivation, all rounding allowances, and the exact-integer implementation are in the linked proof above.

At minimum 20, 84 orientations close by exponent 4,800. The other nine all close by 21,821. The table gives exceptional **cardinality**, which is two less than its terminal factorial order.

| Ordinary cardinality | Exceptional cardinality | Peak width | Last exponent |
|---:|---:|---:|---:|
| 8,247,759 | 2,685 | 2 | 5,413 |
| 7,407 | 5,548,749 | 8 | 5,605 |
| 8,957 | 11,942,067 | 8 | 17,897 |
| 11,942,069 | 8,955 | 10 | 18,012 |
| 7,799,475 | 10,781 | 64 | 21,821 |
| 8,277,383 | 17,649 | 18 | 19,561 |
| 6,269,999 | 18,609 | 14 | 11,800 |
| 13,246,011 | 32,765 | 26 | 13,905 |
| 94,415 | 7,925,627 | 54 | 10,939 |

The first replay used 56,000-bit factorial heads, 115 spare reciprocal bits, a window guard of 24, and a height budget of 54,000. It tested 1,474,586 prefixes. The largest frontier over all 93 cases was 72, attained earlier at cardinalities 8,469,725 and 1,210,287. The last-closing orientation entered its final window at exponent 16,408 with 30 prefixes and had none left at 21,821.

The second replay independently regenerated 62,500-bit factorial heads, used 161 spare reciprocal bits and a guard of 37, and allowed a height budget of 60,000. It tested 1,474,873 prefixes. Both replays exhausted every frontier at the same individual exponent for each of the 93 orientations. The height budgets serve as failure limits: a surviving frontier causes the verifier to reject the certificate.

~~~sh
node verify_weighted_20.cjs --second-precision
~~~

The JSON records both runs, including the factorial neighborhoods and per-window survivor counts. This is an arithmetic certificate for the stated finite cardinality range and unbounded exponents. The full registered H1 remains open. [Registered statement and predecessor credit](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
