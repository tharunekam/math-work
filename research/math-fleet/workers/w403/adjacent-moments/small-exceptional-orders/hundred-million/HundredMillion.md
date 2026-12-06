# One hundred million ordinary orders at three and seven exceptional marks

For \(|T|\in\{3,7\}\) and every odd \(|S|\le100{,}000{,}003\), the distinct positive-exponent sets satisfy \(W_1(S)\ne W_3(T)\). Every minimum, gap and height is included. Using the [separate five-mark result](../../five-mark-orders/hundred-million/HundredMillion.md), the same order range now holds for all three exceptional cardinalities 3, 5 and 7.

The following height bounds hold for **every** finite odd ordinary order, including orders above one hundred million.

| Exceptional cardinality | Greatest exceptional exponent | Meaning in the registered problem |
| ---: | ---: | --- |
| 3 | 2,500,000,275,000,007 | The non-narrow residual may contain triples |
| 5 | 1,250,000,137,500,005 | Both residuals include five-mark cases |
| 7 | 833,333,425,000,004 | Both residuals include seven-mark cases |

Exponents are the registered indices plus one. No adjacency condition enters these bounds. They are numerical exclusions on subfamilies of [the accepted two-hypothesis reduction](../../registered-reduction-budget/reductions/oeis-a359795.R1.H2.R3.H1.R1.lean); neither residual has been closed at arbitrary height and cardinality. The adjacent-support problem is due to @kamijyojapan, with the moment formulation due to @RoaringRagnar and earlier finite triple work by @YizhiJiao and @jknollm.

## Coverage and independent arithmetic

The [earlier complete proof](../SmallExceptionalOrders.md) covers all odd ordinary \(|S|\le13{,}333{,}335\). Each extension begins at the very next integer with its own exact directed factorial state from that receipt. Each traverses all integers through 100,000,001. Of those, 28,888,889 odd orders outside the canonical \(m\equiv1\bmod3\) exclusion are tested at each exceptional cardinality. The next integer is even and 100,000,003 is \(1\bmod3\).

| Additional range only | Primary leading cases | Primary prefix nodes | Max exponent reached | Independent leading cases | Independent prefix nodes | Max exponent reached |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 9,859,052 | 79,323,558 | 37 | 9,859,054 | 76,734,836 | 38 |
| 7 | 5,082,445 | 118,210,649 | 44 | 5,082,445 | 179,001,271 | 46 |

The two searches retain directed 160-bit and 192-bit factorial mantissas, and compute reciprocal bounds independently. The known positive exponents determine the next low bit of the ordinary moment once the next exceptional bit is chosen. Every certified frontier became empty before the budget of 52. The two extra candidates in the independent triple result reflect its conservative starting interval.

For larger odd orders take \(K=100{,}000{,}005\). If the minimum exponent is \(R\ge1\) and the greatest exceptional exponent is \(H\), the smallest \(K\) ordinary exponents have sum at least \(KR+\binom K2\). The exceptional sum is at most \(R+(n-1)H-\binom{n-1}2\). Since \(K!>(n+2)!\), the corresponding ordinary monomial exceeds the entire exceptional moment whenever
\[
 H\le\left\lfloor\frac{K(K+1)/2-1+\binom{n-1}{2}}{n-1}\right\rfloor.
\]
This gives the displayed height bounds. The strict exceptional normalization below 2, low-prefix recurrence and tail bounds are proved in the earlier certificate.

The four exact shard files in each lane preserve every 250,000-integer interval and both rounded factorial endpoints. The verifier checks those intervals in order against its own independently regenerated arithmetic, then checks that every frontier closed and that the final endpoint and counts agree. It uses the same pinned [primary](../verify-small-primary.cjs) and [independent](../verify-small-independent.cjs) implementations used for the first range.

[Exact results and original shard IDs](hundred-million-check.json) · [Full replay](verify-hundred-million.cjs)
