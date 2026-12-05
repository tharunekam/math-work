# A strict valley in a canonical normal congruence quotient of level 42

There is a surjective homomorphism from the registered full group SL₂(ℤ/42) to a group of order 2016 carrying the genuine signed generators S, T and both inverses to their images. The sphere sizes of this quotient at radii 10, 11, 12 are **256, 246, 250**. The quotient preserves bipartiteness, the signed center (S^2), the full order 42 of T, and the exact canonical modular marking. Its preimage in SL₂(ℤ) is a normal congruence subgroup of level exactly 42. The registered full group itself has respective sphere sizes **576, 932, 1508** at the same radii.

Let (S=((0,-1),(1,0))), (T=((1,1),(0,1))). On the first two CRT factors of (G_{42}=SL₂(𝔽₂)×SL₂(𝔽₃)×SL₂(𝔽₇)), take the sign (SL₂(𝔽₂)≃S₃→C₂) and the map (SL₂(𝔽₃)→PSL₂(𝔽₃)≃A₄→A₄/V₄≃C₃). Choose the latter isomorphism to send T to 1; S maps to 0. The sign sends both S and T to 1. Identify C₂×C₃ with C₆ by the ordinary residues. The resulting quotient is (H=C₆×SL₂(𝔽₇)), with marked generators (s=(3,S₇)), (t=(1,T₇)). In particular (s^2=(0,-I)=(st)^3), s has order 4, and t has order lcm(6,7)=42. The parity map on C₆ changes across every generator. The normal kernel in the finite full group is (A₃×Q₈×1), of order 24. Any congruence level for these generators is divisible by 42 since it contains the level translation and the image of T has order 42. The construction modulo 42 proves exactness of the level.

## Verification on the original matrix coordinates

Enumerate all determinant-one quadruples (0≤a,b,c,d<42). There are exactly 48,384. On actual matrices the four moves are ((a,b;c,d)S=(b,-a;d,-c)), its inverse, and ((a,b;c,d)T=(a,a+b;c,c+d)), its inverse. Compute the two small phase maps directly on the entire mod-2 and mod-3 groups and check their consistency on every signed edge. Classify each full matrix by its two phases and physical reduction modulo 7. Every class has 24 members. For every one of the 48,384 physical matrices and all four moves, check that reducing the neighbour equals following the quotient move of its class. A breadth-first traversal reaches all 2016 quotient vertices. Every non-root vertex has a predecessor, every edge joins consecutive labels and the unique root has label zero; these checks prove the exactness of the distances.

The full signed histogram of H is

    1, 4, 11, 20, 32, 52, 84, 136, 188, 238, 256, 246, 250, 228, 150, 70, 30, 12, 6, 2.

The numbers of strict translation minima minus maxima at heights 9,10,11,12 are (30,-12,2,2). Thus the increments from 10 to 11 and from 11 to 12 are (-12+2=-10) and (2+2=4). The coefficients (A_d) in (H(X)=(1+X)A(X)) start a local drop and rebound even earlier: (A_9=134,A_{10}=122,A_{11}=124,A_{12}=126).

Dividing by the remaining order-two canonical scalar gives (C₆×PSL₂(𝔽₇)), where the corresponding three values are 128, 123, 125. There is no need for a noncongruence quotient or a change of generators to produce the phenomenon.

## Minimality within the factors discarded here

For a normal subgroup of (G_{42}) contained in (A₃×Q₈×1), its first two projections have coprime orders. It therefore splits as the product of the projections (raise to exponents that are respectively 1 and 0 on them). On the first projection the only choices are 1 and A₃. On the second the only subgroups of Q₈ normal under SL₂(𝔽₃) are 1, its central order-two subgroup, and all Q₈, since conjugation by T cycles the three cyclic order-four subgroups. All six resulting marked quotients were checked. The other five have unimodal signed growth. Thus the kernel of order 24 is minimal among its own normal subgroups for producing this signed valley. The analogous survey was repeated after also projecting SL₂(𝔽₇) to PSL₂(𝔽₇).

The two independent computations use (i) separate dense field charts with phase arithmetic and (ii) direct physical coordinates on the *original* group at modulus 42. The latter source is `obstructions/canonical_level_42.js` (6cf616a7bd9ccf5125f83135514497335ed2d497) and its untouched full table is `obstructions/canonical-level-42.json` (b60a5315ce4030eb7cc41946c39a8f924ae625ba). No counterexample to the registered full-group statement is asserted.
