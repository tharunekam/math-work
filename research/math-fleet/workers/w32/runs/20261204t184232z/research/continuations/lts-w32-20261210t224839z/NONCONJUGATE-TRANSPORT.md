# Nonconjugate-axis transport with genuine variable rational divisors (research only)

Let p_j be any distinct odd split primes, choose Gaussian factors f_j of norm p_j, Q=prod p_j, m=2^r, r>=2. For h in {0,1}^r let U_h choose f_j or its conjugate. Each has norm Q. At p_j select the root t_h of -1 for which U_h vanishes in the split component i=t_h. Let r_h in [0,Q) be the unique CRT solution r_h=-t_h at each prime. The r_h are distinct. For s>=1 take

    A_h(k)=U_h (r_h+Qk+i), k=1,...,2s
    B_h(l,±)=U_h (r_h+Ql+i(1±2)), l=1,...,s.

Both colors have n=2sm points. These are actual Gaussian integers, not projected type counts. A and B_minus have squared norms Q(x²+1), B_plus Q(x²+9), with x>=Q. Equality of two positive x from these lists forces identical h and index by distinct CRT residues. Cross-height norm equality x²-y²=8 would force (x,y)=(3,1), impossible since Q>=5. Within the same h and x the imaginary heights distinguish all colors. Hence all points distinct.

Every same-group mixed squared distance equals Q[Q²(k-l)²+4], so the 2s distinct labels (absolute gaps 0 through 2s-1) are attained at every one of the m axes, including nonconjugate axes. For each pin the two reflected endpoints in its group share the same label. This is genuine transport, not a claim of additional nonlocal labels at off-group endpoints. Norm equality alone does not identify nonconjugate axes: unique factorization makes U_h and U_j nonassociate except h=j, and conjugate only for bitwise complement. Both target points lie on different horizontal translates in their local coordinates.

At p_j, A_h has zero component at i=t_h and nonzero at i=-t_h (the latter is U_h(-t_h)*(-2t_h)). B_g(+) has zero component at i=t_g, nonzero at i=-t_g (the latter is U_g(-t_g)*(-4t_g)). Therefore p_j divides N(A_h-B_g(+)) iff h_j=g_j. If orientations agree one component vanishes; if they differ both components of the displacement are nonzero. This proves exact variable rational prime SUPPORT, not an assertion of exact higher valuations. In contrast B_g(-) is divisible by rational Q. Thus each of the 2^r supports occurs; complement edges are coprime to Q. The within-group labels 4Q and Q(Q²+4) have gcd Q (Q odd). Hence the complete squared-distance spectrum has gcd 1, without adding corner points.

Every support class contains the distances from one fixed plus endpoint to the 2s collinear pins in the corresponding h. A circle meets their line in at most two points, giving at least s labels in each class. Distinct supports are disjoint actual label sets. Therefore K>=sm=n/2. The family cannot solve the asymptotic root regardless of the number of blocks or quota.

The maximum squared radius is <= Q[(Q(2s+1))²+9]. For the full prime-square CRT modulus Q², the ratio of physical radius to modulus is O(s/sqrt(Q)); choose s=o(sqrt(Q)) to get strict subperiod size asymptotically. This is explicitly the modulus for p_j², not the smaller modulus Q. One may choose arbitrarily separated split-prime blocks with unbounded sum(log(p)/p), using the standard prime number theorem for arithmetic progressions; the formulas apply to any finite such collection. No assertion that the finite small-prime tests establish this divergence.

## Why both rational-Q-divisible endpoints obstruct zero-gap transport

This also gives a refinement for the previous mirror family, where A_h(x)=q U_h(x+iq), x=r_h+Qk, q=1 mod Q; both endpoints B,B' of a reflected pair are rational-Q multiples. Put E=(B/Q) conj(U_h)=alpha+i beta. At each p_j, E vanishes at i=-t_h, so alpha=t_h beta. Reflected E' has same alpha, beta'=2q²-beta; applying the same split relation gives beta=beta'=q² modulo every p_j (2t_h nonzero). Thus normalized perpendicular offset v=beta-q² is divisible by Q, and the normalized horizontal offset a=alpha-q r_h satisfies a=2t_h mod p_j.

For two such pairs at axes h,g with offsets a,b,v,w, the complete progression equation is

    D E = w²-v²,
    D=qQ(k-l)-a+b, E=qQ(k+l)-a-b.

At a matching prime t_h=t_g, D=0 and E=-4t_h !=0 modulo p. At a differing prime E=0 and D=-4t_h !=0. Since Q² divides w²-v², prime-power cancellation forces M_same²|D and M_diff²|E, where the M's are complementary products. For nonconjugate distinct axes both products are >1. In particular if w²=v² then D=0 or E=0, impossible because each has a nonzero residue at a prime of the opposite type. For nonzero difference, writing D=M_same² d, E=M_diff² e yields d e=(w²-v²)/Q²; at most 2 tau(abs(w²-v²)/Q²) ordered scalar matches, with the original congruences still necessary. This is a rigorous obstruction to equal-perpendicular-square transport in the prior rational-Q endpoint model, not a global bound.

The new construction escapes precisely by placing the plus endpoints outside rational Q Z[i]. It still fails via its own exact support partition. Need to avoid all 2^r supports with linear quota mass, or realize substantial reuse in the mixed off-group distances without a disjoint support partition.

## Evidence and review

nonconjugate-transport.js enumerates all mixed pairs for 12 constructed sets and 12 same-cardinality control sets (height 5, 2s points per axis). The control need not share exactly the physical radius. The separate replay uses per-prime CRT roots rather than the inverse of the product's real coordinate, then a dot-product formula and all pairs. It confirms every palette, gcd, radius, designated transport and plus-edge support. It is a same-worker separate implementation, not external independent review. Two small-Q cases are not subperiod and are reported as such. The controls show only modest finite reductions at Q=65, and in one case the constructed palette is worse; no asymptotic improvement is claimed.

The source is exploratory; the exact root remains open. No official submission.
