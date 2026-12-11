# Strict triple determinant obstruction: sharper actual pinned palette bounds

Research only. This strengthens generation 125's weighted Plotkin and generation 126's active-one-sided obstructions in the same rational-Q pin and common squarefree Gaussian orientation model. It is not a lower bound for arbitrary planar points.

At a fixed B=Qz, every normalized squared distance on axis h has residue mod Q independent of its scalar x (the scalar satisfies x=-t_h mod p). At p with selected root t_h, the residue is 2t_h conj(U_h)(t_h) z(t_h); the first two factors are nonzero. Partition primes into U (both split components of z nonzero), O (exactly one zero), Z (both zero). Write H,P,Z0 for their products. All axes in a common residue fiber have identical O bits: changing such a bit changes the label from zero mod p to nonzero, or conversely. Let P_+ be the product of O primes where this common orientation has z(t_h) nonzero; it is constant in the fiber.

## Triple determinant theorem

Choose any three DISTINCT axes h,g,k in one common residue fiber. Partition the primes into four disjoint sets: A where all agree, B where h alone differs from the other two, C where g alone differs, D where k alone differs. Denote the canonical product of majority Gaussian factors in each slot group by a,b,c,d; use A,B,C,D also for their positive rational norms when clear from context. The products B,C,D are pairwise coprime squarefree integers, at most one is 1 (otherwise two words coincide). No O prime varies. Write B_U,C_U,D_U for the U portions and Z_vary for the product of Z primes in B,C,D. Write A_U for the U portion of A and M=A_U P_+.

For pair g,k the common orientation product is ab and the differing product is conjugate(c)*d. On EVERY matching U or active O prime the common residue equation cancels the nonzero quotient component and forces U_g-U_k to vanish at both split components. Dividing the nonzero component of ab shows p divides 2 Im(conj(c)*d). All primes odd, so p divides Im(conj(c)*d)=det(c,d). Thus
    M B_U | det(c,d).
Similarly M C_U | det(b,d), M D_U | det(b,c) (sign does not affect divisibility).
For any two of b,c,d, their determinant and dot product are nonzero. Otherwise their vectors are rationally collinear or orthogonal; their squared norms would have ratio a rational square. Coprime squarefree norms then force both norms 1, contradicting distinctness of the three words. Lagrange's identity therefore gives strict inequalities
    (M B_U)^2 <= det(c,d)^2 < C D,
    (M C_U)^2 <= det(b,d)^2 < B D,
    (M D_U)^2 <= det(b,c)^2 < B C.
Multiplying and using B C D = B_U C_U D_U Z_vary yields the strict condition
    (A_U P_+)^3 < Z_vary.                       (T)
This argument uses matching-prime cancellation alone; the differing-prime projection theorem independently gives the related B_U,C_U,D_U divisibility through the two common projections. Strictness requires BOTH determinant and dot nonzero; squarefree coprime products and at most one empty singleton block establish both. No large-Q hypothesis or equal prime scale is needed.

## Actual palette consequences

1. Condition a residue fiber on its orientation at all Z primes. A triple in that subfiber would have Z_vary=1, whereas A_U P_+>=1. Impossible by (T). Thus there are at most TWO axes per conditioned residue fiber, for any quotient z including one-sided nonunits. If z has s rational target-prime divisors, any actual label occurs on at most 2*2^s axes and on at most two scalar points per axis (a genuine quadratic distance fiber). Therefore for arbitrary orientation/scalar masks and any one rational-Q opposite pin,
    K >= |A|/(4*2^s).
This improves the earlier denominator 8*2^s. In particular K>=|A|/4 whenever one such pin has no rational target-prime divisor. The fiber cap is sharp: the examples below attain four actual points at a single unit pin, not a global palette equality.

2. If P_+^3>=Z0, (T) precludes any triple at all in that residue fiber. For the full equal-quota orientation cube, at least half axes have P_+^2>=P by the involution complementing all O bits. If P^3>=Z0^2, every such good axis has P_+^3>=Z0. Their actual labels lie in fibers of at most two axes and two scalar points per axis, so K>=n/8. This threshold is independent of H and is substantially different from the prior P>4 H Z0 singleton criterion. For O empty and Z0=1, every axis is good and the sharper K>=n/4 applies.

3. If a residue fiber has at least FIVE distinct axes, take any five. Each U prime has at least one unanimous triple among their ten triples (three of five share a bit), and each Z prime varies in at most nine triples. Multiply (T) for all ten triples:
    P_+^30 H^3 < Z0^9,
hence H P_+^10 < Z0^3. Consequently H P_+^10>=Z0^3 gives at most four axes in the residue fiber. In the full equal-quota model H P^5>=Z0^3 gives K>=n/16 by the same good-half involution. This removes the constant slack in generation 126's five-word threshold. In any successful little-o family in this model every rational-Q pin must eventually violate both sufficient linear-obstruction thresholds, and 2^s/sqrt(log n) must diverge uniformly. These are necessary constraints, not a sufficient construction.

## Exact sharpness and verification

To attain four actual equal labels at one pin with z unit at all target primes, choose complementary orientations D=a+ib and conjugate(D), Q=N(D), z=i lambda with even lambda congruent to -1/a mod Q (a is a unit mod every target p). The inverse condition gives b lambda=r_h mod Q, -b lambda=r_g mod Q. Scalar centers b lambda and -b lambda with offsets ±2Q produce four distinct points with identical normalized label (2Q)^2+(1-a lambda)^2. Add the center to each schedule for L=3, three consecutive even scalars on every other axis, and fill B with distinct even real quotients coprime to Q. All normalized labels coprime to Q; three consecutive scalar values give gcd dividing 8Q² and parity of an even quotient gives an odd label, hence gcd one. The explicit finite choices check physical cap and disjointness. There is no asymptotic inverse-size guarantee. Three complete balanced examples n=12,24,48 have actual K=136,570,2300 and max pinned fiber exactly four. They are not asymptotic gains.

triple-census.js enumerates every quotient residue for Q=65,85,221 and deterministic support-multiple samples for Q=1105,32045. It computes actual normalized residues from integer residual vectors, checks every triple and differing-prime determinant, and counts every edge of the three sharp examples. weighted-triple-replay.js is a separate split-evaluation implementation: 68,931 quotient samples, 433,164 axis residues, 860,703 common-residue triples, 2,582,109 matching determinant checks, and 1,129 five-or-more-word fibers, including separated seeds [5,13,101,109] and [5,13,101,109,1009]. It verifies the strict weight and active thresholds and conditioned cap. The five-word check initially used exponent 30 instead of 10 after taking the cube root; the corrected script was rerun and archived, with the same counts. A residue census is not a complete palette experiment; the separate nonassociate and sharp examples count actual full integer norms. Same-worker separate review, no external reviewer. Three elementary Lean algebraic interfaces are staged for the strict determinant cost and product comparison. No official root proof or submission.
