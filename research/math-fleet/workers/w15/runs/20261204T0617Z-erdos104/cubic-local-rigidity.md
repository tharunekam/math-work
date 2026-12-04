# An exact local incidence theorem near the eleven-point circular arc

**Ordinary mathematical theorem (not a Lean-verified local-rigidity theorem).** For j=−5,…,5 put t_j=j/5 and u_j=(1,t_j)/sqrt(1+t_j²). There is an open neighborhood of the ordered tuple (u_j) in (R²)^11 with the following property. If (p_j) lies there and each of the thirteen distinct-label triples with index sum zero lies on a unit circle, then **all eleven p_j lie on one unit circle**. In that neighborhood each designated triple is noncollinear, so all thirteen named centers coincide. This theorem concerns actual nearby configurations, not just C² deformations or a prescribed motion. It says nothing similar for an arbitrary eleven-tuple of planar points.

Here is a sequential proof of the neighborhood assertion. All limits below have only finitely many indices. The exact finite stress and radical bound appear in cubic-jet-obstruction.md and cubic-jet-stress.json. The exact projective joins, Jacobian ranks, and omitted-determinant identity are independently reproducible with check-cubic-projective-circuit.py; see cubic-projective-circuit.md and cubic-projective-circuit-check.json.

## Normalize actual center splits without differentiating a path

If the assertion failed, there would be a sequence of counterexamples tending to (u_j). Each target center tends to zero by continuity of the circumcenter of three noncollinear points. Translate the whole configuration by the negative of a chosen reference center so this center is 0. Still p_j→u_j; write p_j=(X_j,Y_j), X_j>0 eventually. Put ρ=max_e |c_e|>0, w_e=c_e/ρ. Then ρ→0. A subsequential limit of all w_e has one vector zero and a vector of norm one.

Define T_j=Y_j/X_j and G_j=(|p_j|²−1)/(2ρ X_j). The exact circle equation gives, for every j in e,

    G_j = w_e,x + T_j w_e,y − ρ |w_e|²/(2X_j).

Thus the G_j are bounded since every j belongs to some edge. T_j→t_j, X_j→1/d_j, d_j=sqrt(1+t_j²). In the limit G_j is affine in t_j on every edge. The thirteen row operators L_e^t(G)=(t_b−t_c)G_a+(t_c−t_a)G_b+(t_a−t_b)G_c have rank eight, with kernel spanned by 1,t,t³ (see the exact minor in check-cubic-jet-stress.py). Consequently G_j→A+B t_j+C t_j³ on a subsequence, and w_e→W_e=(A,B)+C(b_e,m_e), where t³=b_e+m_e t on e. We have C≠0 since some limiting W_e has norm one and the reference W_e is zero. The limiting auxiliary planar points z_j=(t_j,A+B t_j+C t_j³) are therefore a nonsingular affine image of (t_j,t_j³).

## Twelve collinearities force the thirteenth nearby

For auxiliary points z=(T_j,G_j), set F_e(z)=L_e^T(G), a signed affine collinearity determinant. Start with the five seeds indexed −5,−4,−3,−1,0. Construct the six other points as joins and meets in the projective plane; notation (a,b) means the line through the indexed points.

| New label | First line | Second line |
|---:|---|---|
| 4 | (−4,0) | (−3,−1) |
| 1 | (−5,4) | (−1,0) |
| 3 | (−4,1) | (−3,0) |
| 2 | (−5,3) | (−3,1) |
| −2 | (−1,3) | (0,2) |
| 5 | (−5,0) | (−4,−1) |

These are 12 of the 13 edge constraints. The remaining one is (−3,−2,5). To check its dependency, take the first four seeds as the frame (1,0,0),(0,1,0),(0,0,1),(1,1,1), and the fifth as (U,V,1). Applying the listed cross products gives P_5=(1,V,1) and P_−2=(A_*,V A_*,B_*) in homogeneous coordinates on a generic seed chart; the value of B_* does not matter. Thus P_−3,P_−2,P_5 lie on the line y=Vx identically. This is a polynomial identity for the raw cross-product expressions, not a numerical specialization. At the limiting cubic tuple all points are distinct and no line has four of the points (substitute a nonvertical line into t³; vertical lines meet at most once). All construction steps, and hence those for nearby seeds, are nondegenerate. The same is true after the limiting affine change of coordinates. The 12 constraints therefore locally imply the remaining one.

Use the two affine coordinates of the five seeds and the 12 listed determinant residuals as 22 local coordinates (y,r) near the limiting 11-tuple. Their Jacobian is block triangular in construction order. For each new point the two partials are normals to the two distinct nonparallel construction lines through that point, hence independent. The inverse function theorem applies. In these coordinates the omitted determinant is a smooth function g(y,r) with g(y,0)=0 for all nearby y. In particular

    g(y,r) = integral_0^1 (∂_r g)(y,s r)·r ds.

This is the step that permits arbitrarily large drift of the angular parameters relative to ρ.

There is an equivalent algebraic correction proof useful for formalization. From the current five seed points reconstruct the other six by the table, obtaining an exact tuple z* with all F_e(z*)=0, including the omitted row. For the normalized sequence, z−z*=O(ρ): induct in construction order, using that both residuals at the current point are O(ρ), that perturbing its already reconstructed parent points by O(ρ) changes a determinant by O(ρ) on this bounded neighborhood, and that the two-by-two matrix of the corrected line normals has determinant bounded away from zero. Its inverse therefore gives an O(ρ) correction to the current point. Both z and z* approach the same cubic tuple, even when the five seeds drift by much more than ρ. Expanding the quadratic determinant polynomials between z and z* now gives F(z)=dF(z_limit)(z−z*)+o(ρ). This proves the same compatibility condition with only rational line-intersection formulas and elementary finite-dimensional limits.

## A compatibility condition violated by the exact circle equations

At the limiting tuple, differentiating F_e gives L_e^t(δG−(B+C m_e)δT): each edge there lies on the line with that slope. The nonzero weights λ_e in cubic-jet-stress.json kill both vertex blocks Σ λ_e L_e^t and Σ λ_e m_e L_e^t. All λ_e, including the omitted edge weight, are nonzero. Thus λ annihilates the derivative of the full 13-vector F at the limiting tuple. Since each of the 12 residuals is O(ρ), the integral identity implies Σ λ_e F_e(z)/ρ→0. Explicitly the weighted vector vanishes at r=0, its derivative in r at the limit vanishes, and r/ρ stays bounded. No bound on (y−y_limit)/ρ is required.

But the exact circle equations give F_e(z)/ρ=−|w_e|² L_e^T(1/X)/2. Taking limits yields the necessary equality

    Σ_e λ_e |W_e|² L_e^t(d) = 0.

Insert W_e=(A,B)+C(b_e,m_e). Constant terms and linear terms in m_e drop by the two stress cancellations. Inside each edge b_e=t³−m_e t, so its linear terms also drop. For the quadratic part,

    (b_e²+m_e²)d = t⁶d − 2m_e t⁴d + m_e²(1+t²)d    on e.

The first two terms again cancel. The purported equality reduces to C² Σ_e λ_e m_e² L_e^t(d³)=0, contradicting the strictly positive eleven-point certificate. The index-based operators and integer slopes in the JSON differ from L_e^t and m_e by common positive scaling factors only. This completes the proof of the exact neighborhood assertion.

## Range and remaining problem

The same exact local conclusion holds for **every fixed k≥5**, with t_j=j/k, j=−k,…,k. In fact the sign test on the central eleven points works for every step h>0. Let f(s)=(1+s)^(3/2), and consider the centered tenth forward difference of j↦f(j²h²) on j=−5,…,5. By evenness it is a linear functional on the six values at s_j=j²h², 0≤j≤5. It kills every polynomial in s of degree ≤4 (the corresponding polynomial in j has degree ≤8) and takes the value 10! h^10 on s^5. It is therefore exactly 10! h^10 times the fifth divided difference at these six distinct nodes, since the latter has the same annihilated subspace and takes value 1 on the monic s^5. Now f^(5)(s)=−(45/32)(1+s)^(−7/2)<0 for s≥0. By five applications of Rolle's theorem to the interpolation remainder the fifth divided difference is f^(5)(ξ)/5!<0. Multiplication by the stress scale −120 makes our required residual strictly positive for every h.

The kernel classification extends from the central eleven indices by appending ±l via {−l,1,l−1} and {l,−1,−(l−1)}. Thus any split in the whole finite pattern would give a common nonzero cubic coefficient C and violate the central stress at h=1/k. Equivalently, after obtaining coincidence on the central eleven, propagate the same circle using those pairs of already known vertices: the other unit center through their chord stays away from the near-zero common center because the limiting arc has no antipodal pair. The neighborhood is for each fixed k and may shrink with k. This strictly signed calculation does **not** give a scale-independent quantitative stability constant.

A simpler general observation from the normalization is that, for a fixed finite pattern on such a regular chart, if the limiting edge operators have kernel exactly span(1,t), there can be no splitting sequence: all normalized centers would have the same limit, already contradicting their normalization. Our cubic case has a larger kernel; the nonlinear projective identity and stress are what exclude its additional direction. No principle is known here that forces this cubic pattern, a generic-rank pattern, or a common base circle in every dense real configuration. In particular the result is not a solution to Erdős 104.
