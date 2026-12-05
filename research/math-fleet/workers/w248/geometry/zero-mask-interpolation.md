# Approximate three-point interpolation at every principal modulus

Let U be the 16 rational projective directions from zero-mask-large-prime.md. They include ∞ and 0. Let g be an invertible two-by-two matrix over ℤ/n which sends one of ∞,0 to one of ∞,0 and at least two further distinct U directions to distinct members of U. Assume the U directions are distinct at modulus n, as they are for n>13. Then there is a primitive integral matrix M from the previously enumerated 49,170 rational directions and a positive integer κ at most 132 such that

    g is a scalar multiple of M modulo n/gcd(n,κ).

The scalar is a unit in that quotient. This conclusion holds even when n is a power of a small prime, so three-point projective frames need not be invertible over ℤ/n.

For a chosen triple of incidences write a source direction as (u,v) and a target as (s,t), both primitive. The row (ut,vt,−us,−vs) annihilates the four entries (a,b,c,d) of g modulo n. The 3×4 matrix of these rows has rank three over ℚ because the source and target triples consist of distinct points. Its vector of alternating 3×3 minors is ±κ M written in four coordinates, where κ is the positive gcd of the minors. Laplace expansion, or the adjugate formula on each three-column subsystem, implies κ(M_i g_j−M_j g_i)=0 modulo n for every i,j. Thus the flattened two-by-two minors of M and g vanish modulo n/gcd(n,κ). Since the integer entries of M have gcd one, a fixed Bézout linear combination equal to one recovers the scalar. The invertibility of g forces this scalar and det(M) to be units in the quotient.

The exact replay enumerates all 88,200 ordered image/partially unordered source triples containing a specified zero-entry base pair. The largest cofactor content is 132, their least common multiple is 51,891,840, and the possible nontrivial divisors of any one individual content form a set of only 41 orders. The smallest divisor to remove need never exceed 132; division by their common multiple is unnecessary.

For the primitive rational M define its discrepancy order with g by

    d = n / gcd(n, all six integers M_i g_j−M_j g_i).

This divides n and κ. It is unchanged by any simultaneous left or right multiplication of g and M by an integral determinant-one matrix, since the induced action on the flattened four-entry vectors is unimodular, including on their exterior square. It is unchanged by normalization signs. If Q=n/d, choose λ with g=λM modulo Q. Writing g=λM+Q C modulo n gives a class of C modulo d up to addition of a scalar multiple of M. At every prime dividing d the class of C in Mat₂(F_p)/F_p M is nonzero by minimality of d. For a rational incidence M(u,v) proportional to (s,t), the actual incidence survives at n exactly when det(C(u,v),(s,t)) vanishes modulo d. The choice of λ cannot affect this test.

If two potential rational labels with bounded entries both apply to the same matrix or its marked image, they become proportional modulo a divisor of n of size at least n/132². If n/132² exceeds the absolute bounds on their integer two-coordinate minors, they must already be the same rational projectivity. This also distinguishes neighboring columns of the finite correction calculation.

Run `node verify-zero-mask-interpolation.mjs` to reproduce the triple census, the cofactor gcd distribution and all 41 discrepancy orders. This lemma alone implies no unconditioned comparison between adjacent original spheres.
