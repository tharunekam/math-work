# Five exceptional marks through one hundred million ordinary elements

For every set \(T\) of five distinct positive exponents, one has \(W_1(S)\ne W_3(T)\) for **every odd ordinary cardinality \(|S|\le100{,}000{,}003\)**. Exponents and gaps are unrestricted. As a consequence, if \(\max T\le1{,}250{,}000{,}137{,}500{,}005\), every finite odd ordinary support is excluded regardless of its size. Neither conclusion needs adjacency.

The [previous certificate](../FiveMarkOrders.md) covers through 13,333,335. Two independent exact programs then covered each odd cardinality from 13,333,337 through 100,000,001 after the known congruence exclusion. The next odd order 100,000,003 is \(1\bmod3\), so is already impossible by the canonical argument of @jknollm. The full statement above keeps the original predecessor credit of @kamijyojapan and the moment formulation of @RoaringRagnar.

| Independent computation in the extension | Eligible orders | Leading/minimum cases | Prefix nodes | Greatest depth | Unresolved |
|---|---:|---:|---:|---:|---:|
| 160-bit factorial, directed prefix recurrence | 28,888,889 | 6,714,139 | 104,509,890 | 38 | 0 |
| 192-bit factorial, direct low moments and reciprocal prefix | 28,888,889 | 6,714,139 | 134,906,991 | 39 | 0 |

Each program covered every positive minimum exponent. The largest initial minimum retained in the second computation was 25. The [generic primary and independent algorithms](../../small-exceptional-orders/SmallExceptionalOrders.md) are instantiated at exceptional cardinality five with prefix budget 52. The starting factorial enclosures agree with the last endpoints of both earlier calculations, because that update is independent of the exceptional cardinality. Both arithmetic replays use only integer inequalities. The independently generated prefix frontiers prove emptiness at all heights.

For any larger possible ordinary cardinality take its first \(K=100{,}000{,}005\) marks and put \(R=\min T\). A putative equality forces \(R=\min S\). Those ordinary marks alone contribute at least \(K!2^{KR+\binom K2}\). The exceptional moment is below \(5040\,2^{\sum T}\), and \(\sum T\le R+4\max T-6\). Thus \(\max T\le\lfloor(K(K+1)/2+5)/4\rfloor\) is already impossible, yielding the displayed all-ordinary-cardinality bound. Cases with both larger cardinality and larger exceptional heights remain part of the open registered target.

Each ten-million-order checkpoint is reproduced byte for byte from the archived rows and verified against both its Git blob and SHA-256. [Verifier](verify-hundred-million.cjs) · [Exact results](hundred-million-check.json)
