# Direction packing for mutually separated diameter pairs

Normalize the second-largest distance to 1 and write D>1 for the diameter. Suppose m≥2 diameter pairs form an induced matching. Thus they have distinct endpoints and every cross distance between different pairs is at most 1. Their half-vectors have length D/2; their unoriented directions belong to the circle of circumference π.

Put α=arccos(1/D), so 0<α<π/2. For any two half-vectors v,w the opposite-cross averaging identity gives |v±w|≤1, including the sign for the acute angle θ between their directions. Hence D cos(θ/2)≤1 and θ≥2α. The sorted directions on the angle circle have m consecutive gaps of size at least 2α. Consequently

    D ≤ sec(π/(2m)),       m ≤ floor(π/(2 arccos(1/D))).

If equality holds in the first estimate, all gaps are exactly π/m. For consecutive directions the larger centered cross length is 1. The actual cross inequalities force the midpoint displacement to be zero, since the squared average also includes its squared norm. Thus all midpoints coincide. The 2m endpoints form a regular 2m-gon, and these sites give equality in the stated bound. In particular three separated diameter pairs require 3D²≤4, and equality forces an actual regular hexagon.

Let K be the common intersection of the 2m unit disks centered at all matching endpoints. Every additional segment XY inside K, of length s, has a half-vector whose unoriented direction is within half the largest direction gap of an original half-vector. The largest gap is at most π−2(m−1)α, and hence the nearest direction has absolute cosine at least sin((m−1)α). Opposite-cross averaging applied to this pair of segments gives

    s² + 2D sin((m−1)α) s + D² ≤ 4.

This recovers the sharp √3−√(D²−1) bound when m=2. For all allowed D,m this diameter bound on the intersection itself is sharp: take concentric original pairs at directions 0,2α,...,2(m−1)α, and put the new segment on the bisector of the remaining largest direction gap, again with the same midpoint. Each original cross pair satisfies the unit bound, and choosing the positive quadratic root for s saturates the two nearest constraints. When s>D this remains an extremum of the common disks, not a segment which can occur inside a set of diameter D.

At the equality ratio D=sec(π/(2m)) the quantity D sin((m−1)α) equals 1, so diam(K)≤√(5−D²)−1<1. This rules out unit pairs among sites having no diameter edge to any of the 2m original endpoints. The minimal m=3 algebraic corollary also has a direct physical stock Lean source in geometry/diameter-graph-structure/FourDiskMatching.lean.
