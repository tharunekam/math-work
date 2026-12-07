# An orthogonal interaction term in the square-count lower bound

Consider a finite weighted bipartite tournament with A-side weights p_i and B-side weights q_b. Both parts contain at least two vertices. Put X_ib=1 if i points to b and 0 otherwise, A=Σp_i, B=Σq_b. Write U_i for outgoing mass, d=(Σ_Ap_iU_i)/(AB), ū_A=Bd, and V_A=AΣ_Ap_i(U_i−ū_A)². Set V_B likewise. As in FOURTH_MOMENT.md let s_ij=Σ_b q_b|X_ib−X_jb|, S_A=Σp_i p_j s_ij and H_A=Σp_i p_j s_ij².

Define row means m_i=(Σ_j p_j s_ij)/A, global mean m=S_A/A² and centered pair response L_ij=s_ij−m_i−m_j+m. It is orthogonal, in the weighted ordered-pair space, to constants and to every additive regressor f_i+f_j. Thus

    H_A = S_A²/A² + 2A Σ_i p_i(m_i−m)² + Σ_ij p_i p_j L_ij².

Let r=min(n_A−1,n_B−1), and
    τ=AB d(1−d)−(V_A+V_B)/(AB).
Then the interaction term satisfies
    Σ p_i p_j L_ij² ≥ 4 V_A²/(A² B²) + 4 τ²/r.

The B row has its own degree-variance term and the same τ and r. This adds simultaneously to *any* residual, degree or other additive endpoint projection bounded by the middle term above. The first contribution is independent of support sizes. The rank contribution is available with r≤6 whenever one of the two supports has at most seven vertices, even when the other has many more vertices.

## Weighted Gram decomposition

Let u_i=U_i/B and c_b=Σ_i p_i X_ib/A, and set h_ib=X_ib−u_i−c_b+d. The array h has zero weighted mean on each row and column. Because |x−y|=x+y−2xy for binary incidences, double-centering the pair response yields
    −L_ij/2 = Σ_b q_b(X_ib−c_b)(X_jb−c_b)
             = B(u_i−d)(u_j−d)+G_ij,    G_ij=Σ_b q_b h_ib h_jb.

Both summands are positive semidefinite. Their weighted squared cross trace is nonnegative, explicitly BΣ_b q_b[Σ_i p_i(u_i−d)h_ib]² before the Frobenius expansion's factor two. The square norm of the rank-one degree summand is V_A²/(A²B²). For the second summand take the symmetric positive semidefinite matrix with entries √p_i G_ij √p_j. Its trace is Σ_ib p_i q_b h_ib². Its rank is at most r, since the weighted matrix √p_i h_ib √q_b has a nontrivial left and right kernel from the two centering identities. The sum of squared eigenvalues is at least squared trace divided by r. In the incidence rectangle the constant, row effects, column effects and h are pairwise orthogonal. Expanding its total centered variance ABd(1−d) shows that the trace is τ: the row and column effects consume V_A/(AB) and V_B/(AB). This proves the assertion.

The same calculation gives an exact two-sided residual relation. The weighted squared norm of G is equal on the two sides, since the row and column Gram matrices of the double-centered weighted incidence array have the same nonzero squared singular values. The nonnegative degree cross traces can differ. No stationarity premises are used.

Run `node verify_distance_interaction.mjs`. The replay checks every orientation on the 2×2, 2×3, 3×2, 3×3 and 3×4 supports at five integer weight choices, 23,760 instances. It independently evaluates all ordered response entries, their centered Gram identities, the cross-trace square sum, interaction trace, threshold-independent variance identity, the two rank bounds and the equality of the untruncated common Gram energy. The common trace is positive in 23,450 cases.
