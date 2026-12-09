# Eight sites on at most six distances inside a nineteen-point board

**Theorem.** Let A consist of nineteen distinct real Euclidean plane points determining at most nine positive distances. If some eight points of A determine at most six distances, then at least four positive distances occur on at most nineteen unordered pairs in A.

The eight-site classification is taken from [Amit and Claude, pinned input](https://github.com/alonamit1729/planar-distance-sets/tree/8c970143bd3ad3daa185e199a86cc5b365028025/seven-distances/fourteen). It covers all 1,565 patterns and all physical embeddings by the complete squared-distance matrix, including fourteen moving families.

| Shapes | Order-19 conclusion and evidence |
| --- | --- |
| 942 positive definite rational fixed records | At least four rare distances, including the eleven templates with free reflection axes. [Fixed-core proof and complete tables](fixed.md). |
| 555 algebraic fixed six-color records | Only one reaches nineteen even after faithful finite specialization. Its nineteen-site branch has eight rare classes. [Field driver and receipts](fields-six). |
| 37 algebraic fixed four- and five-color records | A ninth pin bringing the total to at most six gives four rare distances by the [nine-site theorem](../nine-core-nine/README.md). In the remaining branches the calibrated-only search has just records 226 and 259 reaching nineteen, with eight rare distances. No free-axis branch without a nine-point six-color core reaches nineteen. [Proof](fields/README.md). |
| Five-color moving records 398 and 1081 | At least four and five rare distances respectively. [Proof and exception tables](fields/punctures.md). |
| Six-color moving records 556, 597 and 1562 | None can reach nineteen sites. [Two squares, varying scale or angle](moving/two-squares.md). |
| Six-color moving records 137, 368, 1134, 1156 and 1263 | The rational-function extensions have generic order at most twelve. Above twelve the possibilities lie in 243, 217, 221, 169 and 152 fields respectively. The order-nineteen minima are 5, 5, 4, 5 and 4. [Charts](moving/conic-coordinates.md) and [individual grades](moving). |
| Six-color moving records 788, 858, 913 and 1235 | The minima at order nineteen are 4, 5, 4 and 4 respectively. Row 858 includes nonrational generic observers. [Exact spectra and specialization](fields/six-color-conics.md). |

The four- and five-color fixed branch needs only the strong nine-site theorem and the stated physical cardinality bounds. The result gives four there as well, although its individual proof was phrased as a two-rare exclusion. Each rare nonempty residue-distance class yields at least one rare physical class on the same nineteen points. The characteristic-zero injectivity checks justify retaining all nineteen physical sites.

Consequently in a one-rare nineteen-site configuration with nine lengths, **every eight-point subset realizes at least seven distances**. For each choice of three lengths the union of their three distance graphs has independence number at most seven and vertex-cover number at least twelve. This is an ordinary mathematical proof using the linked exact calculations. The complete nineteen-site Lean theorem remains open.
