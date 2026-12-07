# Extension to every division point on the marked rational line

Use the notation of the [cyclic proof](README.md). For each of the two curves let
`S = {P in A(K) : dP=bQ for integers d>0,b}`.
The **only points in S with x(P)/s in P¹(Q) are O, Q and −Q**. In particular, if the auxiliary curve has rank one over K then this exhausts all its K-points with rational image, without an outstanding generator-index condition. No rank upper bound is assumed in the result about S.

First, the torsion in A(K) is trivial. For h=57 the curve has good degree-one reductions of orders 12 and 37 at (q,a)=(11,10),(37,13). For h=868 its good reductions have orders 6 and 37 at (5,2),(37,5). A degree-one place here has completion Q_q because the displayed root of the field polynomial is simple. Its good formal kernel on qZ_q for q≥5 is torsion-free by the formal logarithm. Thus the order of every torsion point divides both coprime group sizes.

Suppose dP=bQ. Divide out the common factor of d,b using torsion-freeness. Any prime dividing d would divide Q in A(K), by Bézout applied to b and that prime. We exclude the particular prime factors needed for the local argument as follows.

| h | proof prime p | three reduced group orders | prime ℓ | (q, a mod q) where Q is indivisible by ℓ | group order, order of Q |
|---:|---:|---|---:|---|---|
| 57 | 1117 | 1053, 1053, 1053 | 3 | (11,10) | 12, 12 |
| 57 | 1117 | 1053, 1053, 1053 | 13 | (37,5) | 39, 39 |
| 868 | 613 | 567, 567, 567 | 3 | (5,2) | 6, 3 |
| 868 | 613 | 567, 567, 567 | 7 | (41,4) | 42, 42 |

For each displayed ℓ, the group order divided by ℓ fails to annihilate the reduction of Q. Thus this reduction cannot be ℓ times another point. The factorizations 1053=3⁴·13 and 567=3⁴·7 exhaust the primes in the proof-place group orders. At the proof prime p itself, if Q=pT, then LQ=p(LT). Since p is coprime to every proof-place group order, each LT lies in the formal group there. Multiplying by p sends a parameter divisible by p into p²Z_p. The nonzero τ_i in the cyclic calculation contradict this. Consequently d is prime to both p and all three group orders.

Choose n₀ with dn₀≡b modulo L. Reduction of d(P−n₀Q) is zero at each embedding. Multiplication by d is invertible on each reduced group, so P has the same projective residues as n₀Q. If its normalized abscissa is rational, the three-disk computation forces n₀≡r with r=0,1 or −1 modulo L. Write b−dr=Lk. At each embedding P−rQ lies in the formal group and d(P−rQ)=k(LQ). If k≠0, write k=p^e u. Additivity of the formal logarithm, now also dividing by the unit d, gives the same leading parameter as before with u replaced by u/d. This common nonzero factor preserves the disagreements among the tangent coefficients for r=±1 and among the pole coefficients for r=0. Thus k=0. Torsion-freeness gives P=rQ. Conversely each of these three points has the indicated rational projective value.

The numerical certificate `saturation.json` can be reproduced with `node saturation.cjs`. The argument determines the rational image on this division hull. It makes no assertion that every K-point lies in the hull, or that Q is globally primitive at primes outside the finite set checked above.
