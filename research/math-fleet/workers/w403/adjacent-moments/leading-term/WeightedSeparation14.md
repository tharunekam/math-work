# Minimum exponent 14 with unrestricted gaps

Let \(W_d(U)=\sum_{I\subseteq U}d^{\overline{|I|}}2^{\sum_{i\in I}i}\). For finite sets \(S,T\) of positive integer exponents, with odd \(1\le c=|S|\le13{,}333{,}335\) and odd \(3\le n=|T|\le13{,}333{,}333\),
\[
                 \min T\ge14 \quad\Longrightarrow\quad W_1(S)\ne W_3(T).
\]
The supports may have any gaps and any maximum exponents. The catalog's indices are one less than these exponents. This proves the corresponding part of @kamijyojapan's adjacent-support target for minimum index at least 13 without requiring adjacency.

The [minimum-15 theorem](WeightedSeparation15.md) covers higher minima. For minimum 14, the directed factorial grid leaves 6,071 cardinality orientations. The [first 5,970 exclusions](WeightedSeparation14Shallow.md) and the [next 99](WeightedSeparation14Residual.md) each have two arithmetic replays. The final two rows now have the following complete results.

| Ordinary \(c\) | Exceptional \(n\) | Last occupied exponent, both checks | Prefixes in first check | Prefixes in second check |
| ---: | ---: | ---: | ---: | ---: |
| 144,927 | 9,004,479 | 259,626 | 191,881,006 | 191,881,011 |
| 1,759,365 | 3,864,027 | 55,839 | 216,844,834 | 216,850,890 |

For the first row, the two computations use different guard precisions and pass all live prefixes across boundaries at 139,288 and 198,000 respectively. Each next segment derives its own directed factorial-head enclosures and applies the [window argument](WeightedSeparation16.md) to the entire incoming frontier. The replay reconstructs these frontiers from the common minimum bit. For the second row, one check uses the original windows. The other shortens a window when doing so lets many parents reuse an earlier common binary prefix. Every selected endpoint stays within the original window bound, and all parents still enter the same exact comparison. The maximum frontier width for this row was 16,532 in each check.

The [final certificate](weighted-separation-14-final.json) records the directed precision settings and the exact count, width, final exponent and remaining frontier at every window. The [final replay](verify_weighted_14_final.cjs) checks the original grid orientation, verifies that the tested rows exhaust the preceding residual set, and reproduces both complete rows on request. An empty frontier excludes every finite continuation regardless of its eventual largest exponent.

```sh
node verify_weighted_14_shallow.cjs --second-precision
node verify_weighted_14_layers.cjs --second-precision
node verify_weighted_14_final.cjs --second-precision
```

For unrestricted odd ordinary cardinality, the [exponent-sum argument](ExponentSums.md) now applies for \(R=\min T\ge14\). With \(k=13{,}333{,}337\), it excludes all exceptional supports in the given cardinality range satisfying \(\sum T\le kR+\binom{k}{2}\). At \(R=14\) this upper bound is \(88{,}889{,}117{,}777{,}834\). Indeed \(|S|<k\) is covered by the theorem, and when \(|S|\ge k\), the term from its \(k\) smallest exponents already exceeds the upper bound for \(W_3(T)\).
