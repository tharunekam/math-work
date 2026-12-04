# Isogeny coverings of two newly generated transverse gaps

The ordinary rank-eleven row pairs (0,1) and (0,5), indexed from zero in fermat-full.md, define transverse Fermat curves with respective 3-isogeny Selmer upper bounds five and three. The two given native columns provide the points A and B of each curve.

Five diagonal covering searches on the rational side used 85,293 congruence lattices and 11,430,360 signed candidate pairs. They produced no primitive solution. The frozen Eisenstein scan includes all thirteen projective nonzero classes of (0,1) and the first three of the four projective nonzero classes of (0,5). It examined 433,026 congruence lattices and 1,078,835,907 signed candidates, finding twenty-one primitive solutions. Exact descent and group addition identify each of them as a signed combination of A and B. Each of the seven group points occurs in three conjugate presentations. The fourth class for (0,5) is outside this frozen receipt. These searches use the explicit quadratic norm bounds printed in the logs.

Use perp_covers.py and perp_eisenstein.py to reproduce the GP job lists and scripts, and perp_snapshot_verify.py with the ordinary point list to reconstruct all twenty-one primitive solutions.
