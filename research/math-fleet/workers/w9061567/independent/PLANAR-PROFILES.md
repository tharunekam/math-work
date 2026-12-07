# Sharp endpoint examples in the Euclidean plane

Each configuration in [planar-profiles.json](planar-profiles.json) consists of sixteen integer points with strictly increasing x-coordinates and no collinear triples. Positive determinant denotes true. Every configuration satisfies the actual H3 assumptions. All its joined pairs have the particular span and chain lengths shown in the table.

| Endpoint span | Chain lengths (false, true) | Endpoint pairs |
| --- | --- | --- |
| 5 | (4, 4) | (10, 15) |
| 5 | (5, 3) | (0, 5) |
| 7 | (4, 4) | (3, 10) |
| 7 | (5, 3) | (0, 7) |
| 8 | (4, 4) | (3, 11) |
| 8 | (5, 3) | (7, 15) |
| 9 | (4, 4) | (5, 14) |
| 9 | (5, 3) | (1, 10) |
| 10 | (4, 4) | (5, 15) |
| 10 | (5, 3) | (5, 15) |
| 11 | (5, 3) | (1, 12) |
| 12 | (5, 3) | (0, 12) |

Run `node verify-planar-profiles.mjs planar-profiles.json` in this directory. The [verifier](verify-planar-profiles.mjs) checks exact integer determinants, every quadruple packet, every triple in every five- and six-set, and both joined-chain types. The [abstract packet classification](SHARP-SPANS.md) gives fifteen indispensable alternatives. This coordinate table proves Euclidean realizability for the listed alternatives.
