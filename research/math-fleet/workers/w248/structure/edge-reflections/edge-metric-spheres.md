# Edge-centered metric spheres, endpoint folds and the original vertex sequence

Give each marked Cayley edge unit length and retain the original group vertices as the points being counted. Fix a marked edge (1,j) with j=S or T. Write Q_d for vertices at distance d from 1 and d+1 from j, H_d for those at distance d from both, and K_d for the fixed points of F_j(x)=jθ(x) in that common sphere (θ is conjugation by diag(1,−1)). The involution exchanges the endpoints, so the number with distances d+1 and d is Q_d. If g_d are the original coefficients, then for every principal level and depth,

    g_d = Q_d + Q_(d−1) + H_d.

The quotient by F_j has root orbit {1,j}. Its distance to a vertex orbit equals the smaller endpoint distance: every projected path lifts from a suitable representative by the automorphism. A strict pair contributes one orbit and each pair of nonfixed equidistant vertices contributes one orbit. Consequently its shell sizes B_d and those M_d at the edge midpoint (vertex distances d+1/2) satisfy

    B_d = Q_d + (H_d+K_d)/2,          M_d = 2Q_d + H_d.

For a generic edge center at metric coordinate 0<t<1/2, the only distances to original vertices are d+t and d+1−t. Their multiplicities, in this order, are Q_d+H_d and Q_d. The other half of the edge follows by reflection. Counts of zero are omitted if only occupied radii are listed.

## Even levels

Reduction mod two gives a bipartition which assigns opposite colors to 1 and j. Thus H=K=0 and Q(z)=P_n(z)/(1+z) is the actual orbit-distance polynomial for either generator. Generic interior multiplicities repeat each Q_d twice, and midpoint multiplicities are 2Q_d. Unimodality of Q suffices for the vertex question because g_(d+1)−g_d=Q_(d+1)−Q_(d−1). Every even level 2 through 1024 has unimodal Q; its first peak equals the first peak of P at 276 levels and is one place earlier at 236. There is a post-first-peak equality only at n=2,4,80. At 509 of 512 levels Q fails log-concavity. Every one of the 512 lists satisfies Q_(d+1)≤Q_d+Q_(d−1) for d≥4.

## Odd levels and an infinite separation

Write r for the first index with H_r>0 for the chosen marking. The following volume bound applies if at least one generic edge center has a weakly unimodal sequence on its occupied radii. With D the diameter and B(1,r) the original ball,

    |G| ≤ (2D+2)|B(1,r)|.

Indeed if Q_r>0, the two consecutive occupied counts Q_r+H_r,Q_r strictly decrease. All later occupied counts are therefore at most Q_r. Each signed sphere above r is the sum of at most two such counts, including the preceding Q_r for the first layer above r, and has at most 2Q_r points. If Q_r=0, no geodesic spelling can start with j or j⁻¹ and have length at least r+1: its length-(r+1) initial segment would reach a vertex closer to that neighbor, giving Q_r>0 by reflection and sign inversion. In any geodesic take the maximal prefix using only the other generator and its inverse. Its product is a power with exponent between −D and D, and its suffix has length at most r. Thus at most 2D+1 translates of the r-ball cover G. This argument includes paths consisting entirely of that other generator.

The previously proved signed Fibonacci sphere bound gives |B(1,r)|≤Cφ^r, where φ=(1+√5)/2. Principal Cayley diameter is O(log n) and |SL₂(Z/n)|≥(6/π²)n³. Generic unimodality at any odd n therefore requires

    r ≥ (3/log φ)log n − O(log log n).

An odd shortest cycle is isometric: a shortcut to the shorter of its two arcs would create two strictly shorter closed walks of opposite parity, one containing a shorter odd cycle. If the odd systole σ is less than n then any shortest odd return contains both kinds of marked generator. Rotation-only odd length cannot return, and a translation-only odd return has length at least n. For each j a rotation and translation of a shortest cycle now places its marked edge at (1,j), with its opposite vertex equidistant at r=(σ−1)/2. No earlier equality is possible because it would close an odd walk of length at most 2r−1. Thus generic edge unimodality for either marking forces σ≥(6/log φ)log n−O(log log n). If σ≥n the asymptotic necessary bound is automatic.

For the infinitely many odd levels n_k constructed in the odd-girth-square-root proof at 36b38de3, the actual signed odd systole is 2log(n_k)/log α + O(√log n_k), α=((3+√13)/2)^(1/4). At both types of marked edge every generic center has a genuine strict valley for all sufficiently large k. More quantitatively Q_r>0 by the covering bound, since (2D+1)|B(1,r)|≤n_k^(log φ/log α+o(1)) and the group has order comparable to n_k³. After the early drop at the two distances r+t and r+1−t, a later occupied shell contains Ω(n_k³/log n_k) vertices by counting the remaining group over at most 2D+2 radii. Its ratio to Q_r is at least n_k^(3−log φ/log α−o(1)). The exponent is approximately 1.38893. These are statements about the continuous choice of center on an edge. The original question samples at group vertices.

## Finite odd-level certificates

The code enumerates SL₂ exactly via its primitive first column (a,c). Choose u,v with ua+vc=1; the second column is uniquely (−v+la,u+lc) for l mod n. Signed BFS gives one distance array. Left multiplication by j⁻¹ and the fixed equations compute Q,H,K without a second distance search. Every original P is cross-checked against the independent all-level coefficient table.

At all 80 odd levels 3 through 161, both strict-side sequences Q are weakly unimodal. Midpoint counts M and folded orbit counts B already have strict valleys at the S edge of n=23. In ranks 13,14,15 the midpoint counts are 2012,2004,2072, the quotient counts are 1009,1005,1038, and the original vertex counts are 1918,2016,2140. This is the sole midpoint or quotient failure in the 160 odd marked examples, while every generic interior sequence in the sample except the n=3 S edge has a valley. For H, the S-marked exceptions to unimodality are n=25,47 and the T-marked ones are n=5,7,9,11,13,15,21,39. These computations leave the root statement open.
