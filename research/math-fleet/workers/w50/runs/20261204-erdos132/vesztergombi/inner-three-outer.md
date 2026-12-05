# Inner vertex and three outer blue neighbors

This helper branch treats the two-circle and degree-one cases in Vesztergombi's rank-one bound, against upstream reduction erdos-132.R2 at 6ffa16ccc18ff4a1c5a7936487edf812ad147c00. It starts from the seven inner/sandwich lemmas in a16bd87ea308a8d4b0476d680da476f1d5248153. The parent worker handles the forbidden N and the final charge.

## The two short flanks

Let v be inner and normalize the relevant distance to 1. Let a,b,c be three sites at unit distance from v, written as displacements from v, flanking the middle ray b on opposite sides. If both adjacent chords |a−b| and |b−c| are at most 1, the configuration is impossible. Convexity supplies z≠v whose displacement has nonpositive scalar product with b. At least one flank, say a, also has nonpositive scalar product with z because b has nonnegative scalar product with both flanks. Thus z is farther than 1 from a and b. Both distances equal the unique longer length, so z is orthogonal to a−b. In the plane it is a nonpositive multiple of a+b. The remaining projection is nonpositive because (a+b)·c=2b·c+(a−b)·c≥1−1=0. Thus z is also farther than 1 from c and is at the same unique longer distance. Three blue sites would lie in the intersection of the circles centered at v and z, an impossibility. This derivation uses the planar determinant sandwich already supplied in the canonical reduction. No assertion about the remaining long-flank cases is made here.

Source context: K. Vesztergombi, On large distances in planar sets, Discrete Mathematics 67 (1987), 191–198, https://doi.org/10.1016/0012-365X(87)90027-6 . The exact short-flank argument above was reconstructed from the canonical distance and convex-hull lemmas.
