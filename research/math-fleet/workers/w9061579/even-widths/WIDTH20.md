# Complete width-20 extensions in A087597

Exactly two ordered pairs (A,B) of positive A087597 terms satisfy floor(B / 10^20)=A. Here T(n)=n(n+1)/2 and D concatenates absolute adjacent decimal digit differences.

| A | B | B = T(m), m | D(B) | D(B) = T(j), j |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 113494431530735564676 | 15066149576 | 2155012423742012211 | 2076059933 |
| 1 | 124407645497886180276 | 15773880023 | 12047121152102578251 | 4908588626 |

The [sharp gap bound](../PREFIX_RESULTS.md) gives 2(2n+1)<7·10^10 for A=T(n), so every possible parent is below 10^23. The [archived inputs](w125-index-pairs.json) are the 147 distinct W125 terms below 10^23 including zero. The source Lean certificate checks membership of those terms. Exhaustion below 10^23 comes from the W125 censuses, including the complete 23-digit sweep. See [the provenance and reproduction notes](ARCHIVE-EXTENSIONS.md). Among the 147 terms, 132 positive parents meet the gap bound. The archived children provide the two pairs above.

For every remaining candidate, the child index m runs through an exact integer interval with max(10^23,10^20·A)≤T(m)<10^20(A+1). There are 115 nonempty intervals. Their union comprises 731,489,156 triangular children. They produce zero new pairs. The fast scanner checks the lowest difference digits modulo 25 and all four-digit chunks modulo 3·5·7·11·13·17·19, passing 11,678,451 values to the exact integer square test. The first filter uses (8D+1) mod 25. The second is an exact triangular-residue lookup for the odd product modulus. Every triangular integer passes both. Candidate endpoints and hits are reconstructed from the original integers. Counters use exact integers throughout the supplied ranges.

| Parent range | Additional triangles checked | Exact square tests |
| --- | ---: | ---: |
| [1, 3000) | 150,363,191 | 2,396,882 |
| [3000, 10000) | 187,446,276 | 2,991,048 |
| [10000, 100000) | 272,150,477 | 4,349,101 |
| [100000, 1000000) | 73,583,619 | 1,175,495 |
| [1000000, 10000000) | 33,116,435 | 529,043 |
| [10000000, 1000000000000000000000000) | 14,829,158 | 236,882 |

[Full per-parent intervals and sector receipts](width20.json) · [Reproducible scanner](scan-chunks.js)

Run `node scan-chunks.js 20 1 1000000000000000000000000` from this directory to repeat the entire new range. Compare the resulting rows with the concatenation of the six sectors in the receipt. The earlier archived children are checked by `from-archive.js`. The upper cutoff is chosen above every possible parent. This is a finite computer-assisted classification for the indicated width.