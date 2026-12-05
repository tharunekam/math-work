# Three more complete fibers and transposition with rational rows

The 64 squarefree divisors of 30,030 supply coefficient classes in the two-prescribed-input Pell construction. Combining these on the 465 anchor pairs from the 31-height catalog with the classes from 78 former four- and five-input models gave 764 distinct pairs and 30,970 pair/class incidences. Exact Pell enumeration through coefficient \(10^{100}\) produced 99,773 coefficient incidences. A 2,128-height square-class join accepted 1,432 third-input incidences exactly. Among its 439 four-or-more marked cells were 88 primitive triples. Seventy-seven triples had four inputs and eleven had five within the search. Three four-input triples lay outside all of the earlier full catalogs. Here are their complete, unrestricted sets of positive inputs.

| Coefficients | All positive inputs | Rank | Proven cutoff |
|---|---|---:|---:|
| 8, 17, 198449 | 1, 3, 172, 1459 | 4 | \(10^{606}\) |
| 1, 6, 2015 | 1, 48, 840, 854 | 4 | \(10^{606}\) |
| 1, 4, 5910337 | 2, 8, 431, 1477583 | 5 | \(10^{876}\) |

The rank-seven height bounds in `CompleteNeighborhoods.md` cover all three ranks. Independent FLINT interval/LLL verification and a complete exact-Pell replay with 30,403 final norm candidates reproduced every row using `verify_dual_certificates.py classcube-three.json.gz`. The initial 64-class join may be reproduced with `threeclass_expand.py`, `threeclass_join.cpp`, the sources and height file from `transpose-trace.json.gz`, and the positive squarefree divisors of 30,030.

## Any rational row and any rational origin

Choose three distinct marked input coordinates \(x_i\ge0\), a rational origin \(p/q<\min x_i\) with \(q>0\) and \(\gcd(p,q)=1\), and a positive rational row \(a/s\) in lowest terms. Set \(D=\gcd_i(qx_i-p)\). The primitive dual coefficients are \(c_i=(qx_i-p)/D\). The new input and its factors satisfy
\[
 n=\frac{aD}{qs+ap},\qquad 1+c_i n=\frac{q(s+a x_i)}{qs+ap}.
\]

For this row to remain positive and integral, the positive integer \(U=qs+ap\) must divide \(a\gcd_i(s+a x_i)\). Indeed, with \(g=\gcd(q,a)\), coprimality gives \(\gcd(U,a)=g\). Thus \(d=U/g\) divides \(D\). Reducing \((a/g)(qx_i-p)\) modulo \(d\) yields \((q/g)(s+a x_i)\). Since \(q/g\) is a unit modulo \(d\), we obtain \(d\mid s+a x_i\). Conversely, each candidate is explicitly checked for integral \(n\) and square product. For two distinct rational rows, their positive divisors \(U,V\) fix \(p,q\) by two linear equations. Consequently, a finite row list admits exhaustive search over all rational origins with at least two specified positive marks. The case \(x_1=0\) forces \(p<0\) and allows the use of source models with just two positive inputs.

Searches used both the 946 distinct positive triples from `AdditionalCurves.md` and 1,994 distinct triples \((0,x,y)\), including pairs from the 16,032-model wide census. Each row list also included the original integer coefficients. The rational rows ranged over all reduced \(1\le a,s\le56\), together with the integers 1 through 128. Larger integer-only lists were checked separately.

| Source triples | Additional rows | Divisor entries | Exact row-pair tests | Successful charts | Distinct shifted targets |
|---|---|---:|---:|---:|---:|
| 946 positive | integers 1–512 | 3,623,520 | 553 | 110 | 3 |
| 1,994 including zero | integers 1–1,024 | 14,669,929 | 58 | 19 | 14 |
| 946 positive | rational rows | 8,280,402 | 862 | 166 | 50 |
| 1,994 including zero | rational rows | 16,757,770 | 2,230 | 390 | 240 |

A quadratic-character fingerprint at 22 odd primes excludes only pairs that cannot both square. Each retained row is checked by an integer square root, and every output is rechecked on its actual primitive cubic. For the 266 shifted target curves projected through \(10^{700}\) within the 30,000-stream budget, 853,955 exact norm candidates yielded 222 curves with two inputs, 34 with three, eight with four and two with five. The two five-input models are \((1,2,53)\) and \((1,5,26)\). The original six-input problem remains open.

`shifted-transpose-trace.json.gz` stores the finite row and projection ledgers. `rational_transpose_fractions.py` accepts the previous positive-source JSON or the enclosed zero-augmented source JSON and the row-height bound. The square and rank certificates on the first three curves are independent of these finite transposition searches.
