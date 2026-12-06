# Shattered neighborhoods near the conference bound

Let G be a diagonal k-avoider on N vertices, B=R(k−2,k)>0 and s=4B+1−N. The existing conference identity provides an exact deficit budget. For each vertex u put a_u=2 deg(u)−(N−1). For distinct u,v put g_uv=B−1−c_uv, where c_uv counts ordinary common neighbors in the color of uv. Put g_uu=0. Then g_uv≥0 and

    4 Σ_(u,v) g_uv + 3 Σ_u a_u² = N(N−1)s.

Use every open red neighborhood, with a −1 in the diagonal position. Write H_ux=2·1_{ux red}−1 and K_uv=Σ_x H_ux H_vx. The number of coordinates where rows u and v agree is (N+K_uv)/2. For u≠v, counting common red neighbors gives

    K_uv = s−3−a_u−a_v−4g_uv,   when uv is red,
    K_uv = s+1+a_u+a_v−4g_uv,   when uv is blue.

The second formula follows by swapping colors. The two endpoint contributions change by +4 when passing from the blue row product back to the red one. On the diagonal K_uu=N. Counting by columns gives Σ_(u,v) K_uv=Σ_u(a_u−1)².

At N=4B we have s=1 and N≥4. The signed first moment is at most 2N². For distinct u,v, Cauchy gives K_uv²≤4(4+a_u²+a_v²+16g_uv²). Use g_uv²≤Bg_uv and the deficit budget. Including the diagonal, the sum of squares is at most N³+16N²+(8/3+4)N³≤12N³.

For general slack with N≥4, 0≤s≤N, one has B=(N+s−1)/4≤N/2, |s−3|,|s+1|≤s+3 and (s+3)²≤7N(s+3)/4. Thus Σ K_uv≤2(s+1)N² and Σ K_uv²≤32(s+1)N³. The second bound follows by adding the diagonal N³, the offset 7(s+3)N³, the signed degree term (8/3)s N³ and the deficit term 8s N³.

Put M=2^q and x_uv=K_uv/N. For −1≤x≤1 the uniform expansion

    (1+x)^q ≤ 1+qx+(2^q−1−q)x²

follows by induction because x³≤x² and the quadratic coefficient is nonnegative. In particular, if Σ x≤C₁N and Σ x²≤C₂N then Σ_(u,v)(1+x_uv)^q ≤ N²+(C₁+C₂)MN. If N≥(C₁+C₂+1)M² this implies (M−1)Σ(1+x_uv)^q<MN². Dividing by M and multiplying by N^q yields the strict full-projection collision inequality for the original graph. The previously staged finite projection argument then supplies q distinct coordinates on which all binary patterns appear.

Consequently at N=4B, the numerical condition 16·4^q≤N suffices. For a general true k-avoider, 36(s+1)4^q≤N suffices and implies the preceding needed range s≤N. All rows are retained, even where degrees are unusually imbalanced. This improves the separate trimmed-row criterion 32(q+1)²4^q≤N at s=1. The elementary bounds and this graph calculation do not establish convergence of the Ramsey roots. The abstract Lean polynomial bound is submitted for native verification. The graph-specific connection is a mathematical derivation pending its own kernel verification.
