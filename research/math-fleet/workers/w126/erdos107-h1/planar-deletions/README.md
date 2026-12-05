# Sharpness on all 16 labels in the rational plane

Fix the same seven labeled triple signs as in the Erdős 107 W126 H1 step. For each single label deleted from 0 through 15 there is an explicit set of 15 points with integer coordinates, strictly increasing abscissae and no three collinear. All prescribed triples that survive the deletion have the required signs. Each example has a negative monochromatic five-set. Each avoids positive monochromatic five-sets, negative monochromatic six-sets, both forbidden joined configurations, and every convex hexagon. Hence dropping any one label invalidates the 15-point analogue even for realizable planar colorings.

The four point sets in `four-witnesses.json` cover all 16 deletions. Read the coordinates from left to right, skipping the indicated label. Positive color means positive determinant on an increasing triple. Coordinates range from 0 to 356808.

| Omitted label | Negative monochromatic five-sets | Largest coordinate |
| --- | ---: | ---: |
| 0 through 5 | 1 | 23956 |
| 6 | 5 | 17745 |
| 7 through 9 | 185 | 32341 |
| 10 through 15 | 185 | 356808 |

Run `python3 check.py four-witnesses.json`. For each labeling the verifier checks all 455 triple determinants, all 1,365 four-point packets and all five-sets. It checks the hulls of all 5,005 six-sets by a separate monotone-chain hull computation and explicitly searches both joined-chain configurations at each endpoint pair. All operations use exact integer arithmetic.

The search started from the classical 16-point convex-hexagon-free example of Kalbfleisch and Stanton, applied a projective change of coordinates, removed one point and rounded to an integer grid while preserving every oriented triple. The coordinates and replay program above suffice to verify the results independently of this discovery procedure. [Point-set provenance and coordinates](https://www.eurogiga-compose.eu/posezo/n16_c1_no_convex_6_gon/n16_c1_no_convex_6_gon.php)
