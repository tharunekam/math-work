# Two triple host groups on one quotient line are impossible

Continue HOST-WEIGHT-26.md and SIX-SHORT-FIBERS.md. Scope: regular ternary translation model (2187,3,27); no symmetry assumption. A host means a three-dimensional vector subspace that is a geometric plane. Distinct hosts share at most one projective point, necessarily short if they share one. Each host contains four shorts. This is not the registered root theorem.

Fix a host H, choose coordinates on H so its short quadrangle is e1,e2,e3,e1+e2+e3, and fix a projective line L in PG(V/H). Every host other than H meeting H and projecting onto L lies in the same five-dimensional vector subspace U above L. Group those hosts by their intersection direction d with H. Let a_d be their multiplicities.

**Claim.** If at least two groups are nonempty then each a_d<=3, and at most one a_d can equal three. In particular the total number of these hosts on L is at most nine, and equality can occur only with multiplicities (3,2,2,2) in the mixed-direction case.

For two hosts of different intersection directions, their intersection has dimension at least one since they lie in U of dimension five. It has exactly one dimension and is outside H, hence short. Distinct hosts of a single group share their direction in H and cannot share any other point. Thus every host in one group meets the hosts of another group in distinct exterior shorts; it has only three exterior shorts. This gives the first inequality.

For the second inequality suppose two groups contain at least three hosts. By the ordered-frame normalization, take their directions to be e1 and e2. Choose a splitting U=H+T with T of dimension two. A host of direction e1 has the form

    {(s, A_first(q), A_second(q), q) : s in F3, q in T}

where A is a two-by-two matrix. The other group similarly has free second coordinate and graph matrix B giving first and third coordinates. Two hosts of the same group have disjoint projective exterior point sets exactly when the difference of their graph matrices is invertible. This follows by solving the equality of both constrained H-coordinates for a nonzero q.

Change the splitting to make the first A zero. Change the basis of T to make the second A the identity, which is possible because its difference from the first is invertible. The remaining 27 choices of A3 are exactly the matrices for which both A3 and A3-I are invertible. These normalizations fix all directions in H and preserve the cap condition; no other normalization of B is required.

For each A_i, B_j, their intersection outside H projects onto the kernel of the difference of their third-coordinate rows. That difference must be nonzero, otherwise they share a two-dimensional vector subspace. The kernel then determines a unique projective quotient point q, and the intersection point has coordinates (B_first(q), A_first(q), B_second(q), q). All nine intersection points must be distinct: a repeated point would belong to two hosts of the same group, contradicting their disjointness outside H. They must all be short, and together with the fixed quadrangle must be a cap.

The exact enumeration has 27 normalized choices of A3, 54 individually eligible matrices B per choice (1,458 in total), and 112,428 unordered triples of B with all pairwise differences invertible. For every triple the thirteen forced short points fail the cap test. Thus two triple groups are impossible. As a diagnostic, the corresponding enumeration of unordered pairs of B has 21,870 structural choices, 270 of which pass the forced-point cap test. Those pair survivors are not complete configurations.

## Reproducible independent checks

The matrix-kernel Python implementation directly solves for each cross intersection and uses precomputed projective pair-line masks, incrementally accumulating the forced cap. It completed without cutoffs; output: normalized third matrices 27; B matrices 1458; structural triples 112428; examples []. Source commit 663c949e486f3892a8aef0a0a62fa49a4da375c6, Git blob 9e720b817a9314b7d47a0ed6793a567c156db2ad, matches locally executed bytes.

The independently generated JavaScript implementation builds each actual set of twelve normalized exterior points, uses set disjointness for same-group compatibility and set intersection for every cross intersection, and directly checks projective pair lines on the resulting cap. It does not use the determinant or matrix-kernel predicate. It completed and asserted all six census counts, including the pair survivors. Source commit b5069679eb506d82f33034b01d7e03240e2fa6d3, Git blob 73368e0e0b165fe149e25db2726eb4a1a1a406e7. Both source files were read back byte-for-byte.

For one nonempty group the nine bound follows from the 108 exterior points of U: each host contributes twelve distinct exterior points and these are pairwise disjoint. The stronger five bound for a single group follows if one invokes the classical PG(4,3) maximum cap size 20 (Pellegrino; see Edel, Large caps in projective Galois spaces, https://www.yvesedel.de/Papers/CapSurvey.pdf): each group host has three distinct exterior shorts and there are at most 16 exterior shorts in U. The mixed-group result and unconditional nine bound do not need that external theorem.

This obstruction is local in the quotient line of an arbitrary host. It can be used as a necessary condition for simultaneous host selection without assuming any linear automorphism or imposing a specific Bose base. No host search interval is reassigned; no complete geometry or Lean kernel acceptance is claimed.
