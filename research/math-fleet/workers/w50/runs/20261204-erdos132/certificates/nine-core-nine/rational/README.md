# All fixed rational nine-site cores at nine distances

Any board containing one of the 499 physical rational records for nine points with at most six distances and having at most nine distances in total has at most 21 points. At orders 19, 20 and 21 it has at least four, five and five rare distances respectively.

The pinned inputs L9.json and solutions9.json are in [the Amit–Claude seven-distance catalogue](https://github.com/alonamit1729/planar-distance-sets/tree/8c970143bd3ad3daa185e199a86cc5b365028025/seven-distances). Three other rational records have negative putative squared lengths. Reconstruction checks all 36 squared distances. The positive, fixed rational cases comprise 493 triangular-metric records and six others with diagonal metrics x²+ty² for t=1,7,15. The two continuous families have separate proofs.

At five old colors the nine pins may force only one old spoke. If it is the only old spoke, the remaining eight sites on at most four fresh circles force a repeated pair. Intersect the old circle with its perpendicular bisector and check both real roots. At four old colors a site with no old spoke and no three equal spokes pairs eight pins at four fresh lengths. If the four bisectors are not one line, two are distinct and nonparallel since they meet at the observer. Checking their exact equations gives the observer. Neither of the two rational four-color cores has a perpendicular bisector pairing four pins: the replay checks this directly. The circumcenters and all real two-old-circle intersections are included in every case. The use of two-component and four-component radical arithmetic for mutual squared distances is described in the twelve-core certificate.

| Order | Marked boards | Fewest rare distances | Minimum peak pair count |
| ---: | ---: | ---: | ---: |
| 19 | 167116 | 4 | 34 |
| 20 | 26716 | 5 | 39 |
| 21 | 1862 | 5 | 45 |

From this directory run `node grade.js recover L9.json solutions9.json` to regenerate cores.json and `node grade.js j` for j=0,1,2,3,4 to reproduce the corresponding grade file. This exact finite computation uses the external nine-point classification. It does not supply a Lean proof of the finite root.
