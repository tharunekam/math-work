# Six missing rational generators and complete positive integer input sets

On each curve below, searching the quartic two-coverings found an independent rational point. Adding it doubled the represented two-descent subgroup and reached the certified upper bound on rank. The recovered coordinates permit an all-height classification of the original product (1+ax)(1+bx)(1+cx).

| Coefficients (a,b,c) | Rank | Quartic parameter (u,v) | All positive inputs |
| --- | ---: | --- | --- |
| (5631,5818,175231) | 4 | (−6927,15185) | 1, 4 |
| (6649,156543,162658) | 5 | (−2393,2302) | 1, 8 |
| (8617,77422,138135) | 5 | (−1997,1701) | 1, 8 |
| (11041,29443,152083) | 4 | (−24868,9169) | 3, 5 |
| (20693,25349,124163) | 5 | (−203,1945) | 1, 3 |
| (78347,144355,170572) | 4 | (19045,1236) | 2, 3 |

The method is the one in [FourthGenerator.md](FourthGenerator.md). For each found parameter the checker reconstructs the three conic coordinates and the exact elliptic point, checks its cubic, and computes the size of the enlarged subgroup in the rational squareclass group. Each class relation is computed with the two independent signed coordinates and rational two-torsion. The compressed packet contains all raw rank records, conic matrices, quartic transformations, points, bounds, finite norm counts and positive square roots. The final curve uses the enlarged coefficient-height estimate in [RankNine.md](RankNine.md).

Decode `six-new-generators.json.gz.b64` as base64 and gzip. Its gzip SHA-256 is 099b2d1a31c63d903aa36b267afd41eace37c966267dd850c47ac550dd491747. Write the `chart` entries to wide-cover-found-INDEX.json and run `close_wide_cover.py INDEX` for each index. This reconstructs all six new generators, the lattice cutoffs and both complete finite projections. The earlier fourth-generator record for (437,75644,107309) is separate.
