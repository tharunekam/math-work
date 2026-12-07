# Frobenius-orbit signature gluing (W104/W23)

Continuation of the overlapping-subfield CRT and degree-21 work. Preserve W23/W10 credit for the earlier exact local sets and W104/W23 canonical a(22), a(26) proofs; no independent priority claim. This is an exact candidate-space theorem, not the universal H4 bound.

Let h_i>=2 be divisors of n, R_h=2^h-1, L=lcm_i R_{h_i}, H=lcm_i h_i. For each i let A_i be a Frobenius-invariant subset of the units modulo R_{h_i}; in the application these are the subfield exponents with differential uniformity at most four. Write O_i=A_i/<2>. A signature is a choice of local orbit o_i in O_i. Call it compatible if, for every pair i,j, the restrictions of o_i and o_j to modulus R_{gcd(h_i,h_j)} are the same orbit. When the gcd is one the requirement is vacuous.

**Theorem.** Compatible signatures are in bijection with global Frobenius orbits of units modulo L satisfying all A_i. Each such orbit has size H. In particular pairwise compatibility of orbit classes, rather than of individual residues, is sufficient: no further cycle or higher-intersection obstruction exists.

Proof. Choose an arbitrary unit representative r_i in each o_i. Put g_ij=gcd(h_i,h_j). For g_ij>1 compatibility defines a unique phase c_ij mod g_ij by 2^c_ij r_i=r_j mod R_{g_ij}; for g_ij=1 use zero modulo one. Multiplication by 2 on the units modulo R_g has order exactly g, because 2^k-1<R_g for 0<k<g. The desired exponents j_i of 2 must satisfy j_i-j_j=c_ij mod g_ij, for then 2^j_i r_i and 2^j_j r_j agree on the overlap. For every triple, after reduction to R_t with t=gcd(h_i,h_j,h_k), cancellation of the unit r_i and the same order calculation give c_ij+c_jk=c_ik mod t, including the vacuous t=1 case.

For each prime p|H write a_i=v_p(h_i), A=max_i a_i, and choose a pivot k with a_k=A. Prescribe j_i=c_ik modulo p^a_i (for i=k prescribe zero). For each pair i,j the triple relation with k proves j_i-j_j=c_ij modulo p^min(a_i,a_j). CRT over distinct primes separately for each i gives j_i modulo h_i satisfying every pair constraint. Now generalized CRT for the moduli R_{h_i}, whose pairwise gcds are R_{g_ij}, constructs the unit d modulo L. It restricts to the chosen signature. Conversely if two phase vectors solve all pair constraints then their coordinatewise differences are congruent modulo gcd(h_i,h_j). Another generalized CRT gives a single common rotation mod H carrying one vector to the other. Thus the constructed global orbit is unique. Finally the order of 2 modulo L is H by the orders modulo each R_{h_i}; multiplication by any unit preserves that order. This proves the bijection.

**Exact normalized ambient lifts.** Set M=2^n-1. The reduction from units mod M to units mod L is surjective, each residue having phi(M)/phi(L) lifts, by prime-power CRT. Each signature therefore yields exactly H*phi(M)/(n*phi(L)) distinct ambient Frobenius orbits, an integer, since its H residues lift to a union of full length-n orbits. In particular if H=n (e.g. the selected degrees include all maximal proper subfield degrees when n has at least two distinct prime divisors), choose ONE reconstructed representative d0 modulo L for each signature. Every unit d0+tL in [1,M) represents a distinct ambient orbit; every orbit satisfying the tests occurs once, with no ambient orbit-minimum calculation. This is a constructive normalized search chart and exact quotient count. When H<n, use the residual rotation by 2^H on the lifts of d0, whose orbit length is n/H.

**Reciprocity.** Inversion acts componentwise on signatures. A signature is fixed if and only if each local orbit is fixed by inversion: the reverse follows from uniqueness of the global orbit. This is a statement about L-orbits, not that all their ambient lifts are reciprocal. The earlier involution-lift formula remains necessary for exact fixed-orbit counts at M.

**Independent finite arithmetic audit.** Using the pinned allowed sets in the earlier degree21 archive (including the authenticated a(22), a(26) and the existing degree24 replay), the local program enumerated signatures, explicitly built their prime-pivot phase vectors, reconstructed global representatives by CRT, verified every restriction, tested inverse fixedness, and checked the number of reconstructed residues times H against the previous weighted residue join. 85 distinct available test families, 25,945 distinct global orbit representatives reconstructed, with all counts agreeing. Seven additional direct exhaustive residue enumerations modulo L matched the reconstructed representative sets exactly: (3,4), (4,6), (6,8), (6,10), (8,12), (6,10,15), (4,6,9). The audit sampled even n=28..500 and selected larger n, restricted to <=5 maximal available tests and <=100000 raw signatures for bounded local execution, not an assertion that other families were tested. The proof is not subject to that computational limit.

Examples (ambient n, tests, number of signatures, survival fraction among units):
- 28: (4,14), 13, 13/1512.
- 30: (6,10,15), 165, 11/3600.
- 42: (6,14,21), 99, 11/1185408.
- 48: (16,24), 1, 1/35389440.
- 60: (12,15,20), 39, 13/86400000.
- 468: (12,18,26), 325, 1/987614208.
- 720: (15,16,18,20,24), 13, 13/82556485632000000.
- 840: (14,15,20,21,24), 429, 143/294967443456000000.
- 1008: (14,16,18,21,24), 33, 11/27184199588904960.

These are necessary tests only, and the theorem improves the construction and quotienting of the search chart rather than claiming an additional exclusion beyond an exact residue CRT join. In particular the degree28/30 canonical Lean joins are still separate; no upper bound of H4 follows automatically. No official filing, no sibling edits, no change to parent gates.
