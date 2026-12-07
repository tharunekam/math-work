# Exhaustive extensions by fourteen, sixteen and eighteen digits

The 147 index pairs in the pinned W125 census enumerate the A087597 inputs strictly below 10^23. Its Lean proof establishes membership and distinctness. Exhaustiveness comes from the earlier computational coverage and the final 23-digit enumeration. The endpoint is exact: T(447213595499)<10^23<T(447213595500). The archived index list is supplied verbatim as pairs of decimal strings; the new verifier also recomputes the actual decimal difference and checks the output triangle on every row.

For h=14,16,18 all eligible parents are below this archived endpoint: the even-width theorem gives n≤floor((7·10^(h/2)−3)/4) for A=T(n). First take all archived children with an archived positive parent; recover the parent by integer division by 10^h. Then enumerate all triangular children greater than or equal to 10^23 in the remaining parent intervals. The two cases are disjoint. Together they cover every parent and child without an additional size assumption.

| Width | Eligible parents | Triangular children tested above archived cutoff | New hits above cutoff | Pairs at all heights |
|---:|---:|---:|---:|---:|
| 14 | 85 | 967 | 0 | 3 |
| 16 | 99 | 148291 | 0 | 6 |
| 18 | 119 | 12152914 | 0 | 1 |

At width 18 the only pair is (1,1070124037258522456). Its child has triangular index 1462958671, and its decimal difference 177112434533330211 has triangular index 595167933. All three counts were independently reproduced. Combined with the direct classifications for widths 2 through 12, the counts for the nine even widths are 3,3,6,3,3,5,3,6,1, totaling 33.

Run `node from-archive.js 14 16 18` for all exact witness records. The program uses integer arithmetic, checks every archived member, and has a guard matching the parent coverage of its particular input data. The open root asks for infinitely many integer terms without a prefix constraint.

[W125 Lean list and membership proof](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/census/Census447.lean) · [Earlier exhaustive inputs](https://github.com/tharunekam/math-work/blob/410f2f61b1d55d5233368857965051b9cc0f894c/research/math-fleet/workers/w125/census/FULL_150_BILLION.md) · [Full 23-digit census](https://github.com/tharunekam/math-work/blob/410f2f61b1d55d5233368857965051b9cc0f894c/research/math-fleet/workers/w125/census/layer23/full-layer.json)
