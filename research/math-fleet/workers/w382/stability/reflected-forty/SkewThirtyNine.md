# An upper bound of 38 when at most one member of each reflection pair is occupied

Every four-term-progression-free 41-point set in [1,90] would have **at least three complete reflection pairs**. Delete one member of every complete pair. The resulting set has at most one member per pair and therefore at most 38 members by the finite result below.

Label {i,91−i} by i, with each singleton oriented toward its smaller or larger member. We exhaustively tested all orientations with at most six empty pairs. Up to reflection, label 23 is either occupied with positive orientation or empty. The two searches visited 13,027,945 and 2,881,074 nodes. There are zero valid assignments in either case. All seven omission counts from zero through six have zero solutions. The search rules and their exhaustive coverage are given in ReflectionPairLowerBound.md.

A 37-point example with no complete pairs is

1, 2, 3, 7, 10, 14, 15, 16, 19, 20, 21, 23, 24, 30, 32, 33, 34, 45, 47, 49, 50, 52, 54, 55, 62, 63, 65, 69, 73, 78, 79, 80, 82, 83, 85, 86, 87.

The verifier tests every physical progression on this example. This puts the maximum with no complete pairs in {37,38}. The separate high-pair census in hourly run 361e25ac-3998-8321-91a2-930d140f7b57 bounds the number of full pairs in any 41-set by 15.

Run `node verify-skew-39.mjs` to reproduce both complete searches and the direct construction check.
