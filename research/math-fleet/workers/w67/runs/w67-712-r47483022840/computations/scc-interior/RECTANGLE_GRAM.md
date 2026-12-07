# Rectangular capacity and a support-independent interaction charge

Throughout A and B are the total weights of two finite nonempty parts. Write p_i,q_j for the weights, X_ij for the indicator of i→j, U_i,U_j for the outgoing masses, and d=ΣpqX/(AB). Put u_i=U_i/B, c_j=1−U_j/A, m_ij=u_i+c_j−d and h_ij=X_ij−m_ij. All weighted row and column sums of h vanish. Use the common squared Gram norm from DISTANCE_INTERACTION.md,

    E = Σ_{i,k}p_i p_k (Σ_j q_j h_ij h_kj)².

Let f,g be arbitrary real test functions on their respective parts, with unnormalized centered square sums F=Σp(f−f̄)² and G=Σq(g−ḡ)². Their signed incidence remainder satisfies

    C = Σpq f_i g_j h_ij,       E F² G² ≥ C⁴.

Indeed use the matrix K_ij=√(p_i q_j) h_ij. Centering both tests preserves C, and |C|≤√(FG) ||K||op. The fourth power of the greatest singular value is at most E. When a variance vanishes C=0. This bound holds for arbitrary support size. For r=min(n_A−1,n_B−1)>1 and τ=Σpq h² it improves the finite-rank lower bound to

    E ≥ τ²/r + [r/(r−1)](C²/(FG)−τ/r)_+²     (FG>0).

Indeed the greatest squared singular value λ is at least C²/(FG) and τ/r; the remaining at most r−1 nonnegative squared singular values sum to τ−λ. Consequently E≥λ²+(τ−λ)²/(r−1), an increasing function for λ≥τ/r. At r=1, E=τ².

## One circulation for the four group pairs

Partition each part into two groups. Denote their weights by a₀,a₁ and b₀,b₁. Put N_st=Σ_{A_s×B_t}pq m_ij and Ψ=Σ_{A₀×B₀}pq h_ij. The four remainders are Ψ,−Ψ,−Ψ,Ψ because all row and column totals vanish. Capacity on each group rectangle gives the exact necessary interval I,

    −N_st ≤ (−1)^(s+t) Ψ ≤ a_s b_t−N_st,        s,t∈{0,1}.

In particular I must be nonempty. For nonempty groups F=a₀a₁/A, G=b₀b₁/B, so E≥dist(0,I)⁴/(F²G²). One may also substitute dist(0,I) in the finite-rank improvement. This uses no knowledge of individual arcs.

For threshold one, group all U≤1 together on each side, with total weights a and b. Write r=(1−U)_+, e=(U−1)_+, Z_A=Σ_Apr, D_A=Σ_Apr², T_A=Σ_Ape, E_A=Σ_Ape², and similarly on B. The mean U of the low and high groups is 1−Z_A/a and 1+T_A/(A−a), respectively, and analogously on B. Therefore N_st=a_s b_t [1−d+mean(U_A|s)/B−mean(U_B|t)/A] is determined by Z_A,Z_B,T_A,T_B,d and the two low masses. Furthermore Cauchy gives aD_A≥Z_A² and (A−a)E_A≥T_A², and the two B inequalities. Empty groups contribute zero to the rectangle formulas without division. An immediate weaker consequence is (a−1)(b−1)≤1−Z_A−Z_B, because the combined outgoing mass from the two low groups is a+b−Z_A−Z_B and every pair of low vertices contributes once.

## Direct charge for opposing residual and excess

Take f=r on A and g=e on B and denote the actual directed charge by J_B=Σpq r_i e_j X_ij. Then

    C = J_B−(1−d)Z_A T_B−(Z_A−D_A)T_B/B+Z_A(T_B+E_B)/A,
    F = D_A−Z_A²/A,        G = E_B−T_B²/B.

This follows by expanding m and using r_i U_i=r_i−r_i², e_j U_j=e_j+e_j². Thus the same directed charge priced in OVERFLOW_RESOURCE.md also gives a lower bound for the common Gram term without requiring a small support. Intersecting any feasible interval for J_B with this identity gives the corresponding rectangular charge. Reversing the named parts is allowed because the new interaction is the negative transpose of the old one. The argument supplies a fourth-moment charge, distinct from the orthogonal additive endpoint covariances in EXCESS_PAIR_PROJECTION.md.

Run `node verify_rectangle_gram.mjs`. The executable checks both signed remainder identities, all four integral capacity constraints, the actual and projected squared Gram bounds, and the directed-charge formula at three thresholds on every matrix through 3×4 for four weight patterns. It is a diagnostic for the real-weight derivation above. No new stationary numerical mass threshold is asserted in this note.
