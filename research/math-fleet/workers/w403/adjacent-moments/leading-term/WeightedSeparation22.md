# Arbitrary exponent gaps with minimum exponent 22

Let \(S,T\) be finite sets of positive weight exponents of odd cardinalities \(c,n\). If \(1\le c\le13{,}333{,}335\), \(3\le n\le13{,}333{,}333\), and \(\min T\ge22\), then \(W_1(S)\ne W_3(T)\). The exponents can be arbitrarily large. Here \(W_d\) is the rising-factorial moment defined in the [narrow-window theorem](NarrowTenMillion.md).

Under equality the two minima are equal. The earlier canonical theorems handle \(c\equiv1\bmod 3\) and \(c=n+2\). For unequal terminal orders \(p=\min(c,n+2)\), \(q=\max(c,n+2)\), apply the [normalized factorial intervals and binary-prefix inequalities](WeightedSeparation.md). For every least exponent \(R\), the normalized factor for order \(v\) lies between \(1+1/(v2^R)\) and \(v2^R/(v2^R-2)\). The latter interval shrinks with \(R\) in its upper displacement from one. We first bound the permissible factorial gap at 22. Given a candidate pair, we test both endpoints of the sharper interval separately at every relevant \(R\).

All 6,666,667 odd orders in the 61-bit grid were examined. Exactly 83 smaller orders require a local search. Their neighborhoods yield 85 pairs whose larger order exceeds the smaller one. None of these neighborhoods reaches the circular join. Of the 85 pairs, 21 retain at least one possible exponent after the two-sided comparison. They give 26 pairs with a specified exponent. Removing impossible orientations by the canonical cardinality exclusion and the requirement \(n\ge3\) leaves the following complete list of counts.

| Least exponent | 22 | 23 | 24 | 25 | 26 | 29 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Oriented cases | 19 | 6 | 2 | 1 | 2 | 1 | 1 |

For each of the 32 oriented cases, the exact low binary digits force one of the two ordinary bits for either choice of the next exceptional bit. An outward-rounded upper bound on all future reciprocal contributions and the current lower bound then test each prefix. The [derivation of the truncation and rounding bounds](WeightedSeparation.md) applies to both orientations. Each fine factorial enclosure was checked against its original grid interval to preserve the common scaling. All 32 frontiers emptied. The trees visited 138,304 prefixes, with largest frontier 148 and greatest exponent examined 3,074. The largest tree, with cardinalities 7,138,629 and 599,015 at minimum exponent 22, visited 85,489 prefixes.

The complete calculation was repeated with 4,000- and 4,700-bit factorial bounds and different precision budgets for the prefix intervals. Both runs gave identical node count, peak width and ending depth for every case. The height budgets bound only the computation. An unclosed frontier causes the verifier to fail. [Certificate for all neighborhoods and cases](weighted-separation-22.json) · [Reproduction source](verify_weighted_22.cjs)

~~~sh
node verify_weighted_22.cjs --second-precision
~~~
