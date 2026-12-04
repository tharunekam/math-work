# Trace recurrence for a full regular prime polygon at twice its order

Let p≥17 be prime. Any general-position planar set of 2p points containing all vertices of a regular p-gon has at least p distinct positive distances. The proof uses three anchored old-length hits and consecutive triples in two ordered cosine lists. No finite computation or bound for torsion points on curves is needed here. The smaller prime orders 11 and 13 also follow from the [finite reduction](full_prime_polygons.md), and orders 3,5,7 fall under the finite real theorem through seventeen sites.

## Three old-length hits

Normalize the polygon vertices to ζ^a for ζ=exp(2πi/p). A point whose distances to three distinct vertices are positive polygon chord lengths must be a polygon vertex. We recall [the prime-grid trilateration proof](../concurrent_review/prime_grid_trilateration.md) for completeness. Subtract its squared-distance equations for these three anchors. In the unknowns X and conj(X) this gives two linear equations over K=Q(ζ). Their determinant is nonzero because the three anchors are noncollinear. Thus X belongs to K.

Use the discrete valuation of K at π=ζ−1, normalized by v(π)=1. Its residue field is F_p since Φ_p(1)=p. Conjugation preserves the prime and acts trivially on the residue. The quotient (ζ^a−1)/π is integral and reduces to a modulo p for a represented by a nonnegative integer. In particular the order of 1−ζ^j is one whenever j is nonzero modulo p. These valuation facts also follow from p=∏_{j=1}^{p−1}(1−ζ^j): each quotient by π in that product is a unit at the prime. In the integral power basis 1,π,…,π^(p−2), the integer terms c_i π^i have distinct orders modulo p−1; dividing by the unique smallest power of π leaves a local unit. This describes the valuation also for quotients of such integers.

A hit at anchor ζ^a with chord step j gives N(X−ζ^a)=N(1−ζ^j), where N(u)=u conj(u). Thus v(X−ζ^a)=1, and U=(X−1)/π is integral at the prime. Write u∈F_p for its residue. Dividing the norm equation by N(π) and reducing gives (u−a)²=j², so u−a=±j in F_p. The original vertex ζ^u therefore realizes that same chord length to ζ^a for each of the three anchors. Equality of these three squared distances determines the original point uniquely by the invertible linear system, proving X=ζ^u.

## Aligning two lists with one deletion

Write h=(p−1)/2, θ=2π/p, T_j=2cos(jθ) for 0≤j≤h, and C_j=2−T_j for 1≤j≤h. The T-list is strictly decreasing and the C-list strictly increasing. The sequences obey

    T_j + T_(j+2) = T_1 T_(j+1),
    C_j + C_(j+2) = T_1 C_(j+1) + (4−2T_1).

Both recurrences still hold on three consecutive indices taken in reverse order. When two equisized ordered lists each omit one position, align their remaining entries in order, reversing one list if necessary. At most one adjacent index pair in each retained list fails to be consecutive. Splitting the alignment at these at most two gaps produces at most three blocks consecutively indexed in both lists. If at least seven positions remain, one block has three consecutive positions.

Suppose in contradiction that the given 2p-site set has at most p−1=2h squared lengths. Any added point repeats a distance to some pair of the p grid vertices, hence lies on a polygon reflection axis. Each of these p lines contains a grid vertex and can contain at most one extra site by general position. The center would occupy every line and preclude the other extras. There are therefore exactly p noncentral extra points, one on each axis, of the form r_i ζ^i with real signed r_i≠0,1.

For an extra point of signed radius r its spokes have h+1 distinct squared lengths S_r={1+r²−rT_j:0≤j≤h}. Their intersection with the h old squared lengths C={C_1,…,C_h} has at least one member by the 2h bound. It has at most one: apart from the one axis-fixed grid vertex every projection value occurs at two vertices, so two different old values would give three old hits, forcing this disjoint extra onto the original grid. Thus S_r omits exactly one spoke when restricted to fresh values. The h fresh values S_r outside C must be identical as a set for all extra points because the entire fresh budget is h.

For any two signed radii r,s, matching their fresh values matches their two T-lists, each with one deletion, under the affine transformation

    T_k = (s²−r²)/s + (r/s) T_j.

It matches in order when r/s>0 and in reverse order otherwise. There are h≥8 surviving positions, so there is a common consecutive triple. The homogeneous T recurrence on both lists forces the translation term to vanish, since 2−T_1≠0. Thus s²=r². The possibility s=−r would equate two old traces up to a minus sign, which is impossible for an odd-order polygon: cos(kθ)=−cos(jθ) would give 2k≡p±2j modulo 2p. All signed radii are therefore the same r, so the p extras form the second complete regular p-gon rζ^i.

## The second polygon

The internal squares of the second polygon form r²C. By exchanging the two polygons, the three-old-hit lemma also shows that the common cross-distance list S_r meets r²C in exactly one value. Explicitly any vertex of the first polygon is off the second grid, and its h+1 cross distances have the same one-singleton and h-double multiplicities as before. As |S_r|=h+1 and the total palette has size ≤2h, the h−1 internal values of C outside S_r must coincide with the h−1 internal values of r²C outside S_r.

Delete from each of the two increasing C-lists the index of its unique cross-distance hit. Their remaining h−1≥7 values match in order with scale r². On a common consecutive triple the inhomogeneous C recurrence above forces its constant 4−2T_1 to equal r²(4−2T_1), hence r²=1. The positive sign would duplicate every original vertex. For r=−1 the two odd grids together are a regular 2p-gon, which determines exactly p positive chord lengths. Both alternatives contradict the assumed 2h bound, completing the proof.

Earlier [finite regular-core work](../../dihedral/geometry.md) already covered the small orders through 31 with arbitrary extras in this cardinality range. The trace argument above is uniform for every prime p≥17. The theorem concerns configurations containing the full regular grid and does not resolve unrestricted real configurations.
