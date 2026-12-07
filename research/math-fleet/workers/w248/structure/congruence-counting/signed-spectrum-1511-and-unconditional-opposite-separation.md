# The original signed sphere sequence at level 1511

A complete traversal at this prime counts all 3,449,794,320 determinant-one matrices. The signed diameter is 52. The unique maximum is at radius 41 with 597,643,556 matrices. The last five signed ranks, at radii 48 through 52, are 12,658, 4,042, 1,062, 106 and 12. The ranks increase strictly up to radius 41 and decrease strictly afterwards.

All twelve terminal matrices are recorded in prime-phase-row-complete-1511.json. They form six opposite pairs and none is a signed power of the upper unipotent generator. The separate mixed-geodesic computation in signed-circle-1511.json gives both signed lengths for every cyclic exponent. All 3,022 individual values agree exactly with the phase-row breadth-first distances. The circle has maximum signed distance 51, whereas the full diameter is 52.

This removes the only exception in opposite-terminal-splits-through-48.md. For every modulus n≥1341, any two signed terminal splits in opposite exponent clusters have projective right distance at least 49, without a terminal-population restriction. At the sole arithmetic survivor (1511,49), the candidate negative translation has distance 51, strictly below the diameter.

Run `node prime-phase-row-traversal.cjs 1511` to regenerate the projective and signed ranks, both cyclic distance lists and the twelve terminal matrices. The traversal uses 32-bit cyclic phase rows. A separate routine using short integral geodesics produced the signed circle. The general implication for opposite splits also uses the exhaustive ledger of the through-48 calculation.
