# A distance-51 opposite terminal gap at level 1797

In the original signed Cayley graph of SL(2,Z/1797Z), the diameter is 52. The sphere sizes increase strictly to 889,838,928 at radius 42, then decrease strictly to 118 at radius 52. The preceding sphere contains 1,418 elements. The full traversal accounts for all 5,158,108,800 signed matrices.

The two negative translations −T^51 and −T^(−51) are terminal. Their positive counterparts have distance 51, and the right distance between the two negative matrices is exactly 51, the distance of T^102. This is a physical realization of the distance-51 row in the finite opposite-gap sieve.

All 118 terminal matrices are upper triangular. The n-cycle of positive translations contributes 56 and its negative mate contributes 58. The other four have diagonal (598,598) or (1199,1199), with off-diagonal entry 299 or 1498 in either case. Both diagonal units square to one modulo 1797. In scalar-times-translation coordinates the four are precisely ±598 I T^(±898). The two scalar signs give the distinct CRT sign choices at 3 and 599. The final two exponents are the nearest residues to the midpoint of the odd cyclic group.

The data file gives every signed and projective sphere size, every distance on both marked translation curves, and all terminal matrices. Run `node inplace-primitive-phase-row-traversal.cjs 1797` to regenerate its complete contents.
