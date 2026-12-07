# The finite-rank centered-distance bound

Let the sides of a finite positive weighted bipartite orientation have masses A,B. On side A, let s_ij be the opposite mass distinguishing the outgoing sets of i,j. Define S=Σ_ij p_i p_j s_ij, H=Σ_ij p_i p_j s_ij², m_i=Σ_j p_j s_ij/A, m=S/A², L_ij=s_ij−m_i−m_j+m. Write U_i for outgoing mass, ū=Σ_i p_i U_i/A and V=AΣ_i p_i(U_i−ū)². Set k=min(n_A−1,n_B), t=S/(2A), v=V/(AB). For k≥2,
   
    Σ_ij p_i p_j L_ij² ≥ 4[t²/k + k/(k−1)(v−t/k)_+²].

For k=1 the left side equals 4t². Orthogonality gives H=S²/A²+2AΣ_i p_i(m_i−m)²+Σ_ij p_i p_j L_ij². Thus the coefficient 1+1/k multiplying S²/A² is available simultaneously with every lower bound on the middle term from additive endpoint regression. The extra positive-part improvement may be discarded. A second bound on the same interaction energy is combined by taking a maximum.

## Proof

Write X_ib for the binary orientation matrix, c_b=Σ_i p_i X_ib/A and G_ij=Σ_b q_b(X_ib−c_b)(X_jb−c_b). The identity |x−y|=x+y−2xy for binary entries yields L_ij=−2G_ij. Set C_ij=√(p_i p_j)G_ij. This matrix is positive semidefinite with rank at most k, since its centered generating columns are orthogonal to the vector with coordinates √p_i. From s_ii=0 its trace is −Σ_i p_i L_ii/2=S/(2A). Orthogonally projecting the generating rows onto the direction with entries √(q_b/B) splits C into a positive semidefinite matrix and a rank-one matrix with entries √(p_i p_j)(U_i−ū)(U_j−ū)/B and trace v. Its greatest eigenvalue x is therefore at least max(v,t/k). Pad the eigenvalues to length k with zeros. The sum of their squares is bounded by x²+(t−x)²/(k−1) from below. This equals t²/k+k(x−t/k)²/(k−1). Multiplication by four proves the inequality. When k=1 the only possibly nonzero eigenvalue is t. The argument assumes no stationarity or face-cover conditions.

## A separate bound for a single excessive row

In a stationary model suppose exactly one A vertex has U_i>1. Its clipped weight p≤1 gives T_A=p(U_i−1)≤B−1. It has weight at least T_A/(B−1), so vertices with r_i=(1−U_i)_+>0 have total weight at most A−T_A/(B−1). Weighted Cauchy gives D_A/Z_A≥Z_A/[A−T_A/(B−1)] when Z_A=Σp_i r_i>0 and D_A=Σp_i r_i². Interchange A and B for the opposite estimate. Both results apply in particular to a five-by-five counterexample with four generic marks and positive excess on each side.

Run `node verify_finite_trace_projection.mjs` to check the ordered-pair identity and the exact integer form of the bound on all orientations of the five small support sizes in the replay.