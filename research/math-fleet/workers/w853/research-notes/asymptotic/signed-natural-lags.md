# Signed Frobenius bounds and the degree-five contribution

Keep the notation of cutoff-170.md. Write C=H E H, V=diag(v), R=V B₀ V and B=P(R−V C V)P−Y, where Y=PvvᵀP/n has Frobenius norm at most gamma. Set A_d=sum_i a_i a_{i+d}(1−a_i a_{i+d} d/n). Applying Cauchy–Schwarz and natural scale enclosures to each actual path, signed-natural-lags.js proves that −17.800≤A_{d+1}−A_d≤3.330 for the active positive prefix distances, and that the standard deviation of r_i=n(B₀²)_ii is ≤.080. Since <B₀,C>=2 sum delta_d A_d/n³, Abel summation gives

    −3.330q/n ≤ <B₀,C> ≤ 17.800q/n.

Write D₂≥sum(v_i−1)², t=max|v_i−1|, dV=max|v_i²−1|, R₀=.391, g=sqrt(R₀ D₂/n), g0=sqrt(2 A₄ q/n), z=v_+²g0. Then ||(V−I)B₀||_F≤g and ||V²B₀V²−B₀||_F≤(2+dV)(2+t)g. Applying the preceding signed interval after moving both V factors in the Frobenius cross term gives

    ||B||_F ≤ gamma + sqrt(X² + z² + 2(3.330 q/n + (2+dV)(2+t)g g0)),

where X² bounds ||V B₀ V||_F² from the existing squared-scale feedback. Projection is contractive in Frobenius norm. This bound concerns the actual stochastic endpoint and thus also the absolute marginal covariance |B|.

For the reverse bound, <B₀,R−B₀>=2 sum_i(v_i−1)r_i/n + sum_ij (v_i−1)(v_j−1)(B₀,ij)². The latter is nonnegative by the Schur product theorem. The first sum without its factor two is at least −[sigma s_- q/n+.080 sqrt(D₂/n)], using the signed total scale-mass bounds. Also <B₀,Y>≤lambda₀ gamma and <B₀,VCV>≤17.800q/n+(2+t)gg0. Subtract these costs from the true natural second trace floor, taking twice the signed scale-mass cost. A positive result b yields tr(B²)≥b²/sigma by Frobenius Cauchy–Schwarz. Use this in the positive paired trace budget.

For the small-displacement bivariate Taylor remainder, in the established positive majorant CΔ group tB₀ and P U T U P. The first two terms in their squared Frobenius upper bound are t²sigma and z²; their cross term is at most 2tqJ(b) from the same natural Fourier seminorm employed by the mixed contraction. The remaining scaled natural PSD term has trace at most (1+1/t)D₂/n and the rank-one term has norm at most gamma. Adding these gives the new bound for ||CΔ||_F. It also bounds ||G||_F for the signed increment G, by the contractive cross-covariance factorization.

In degree five write r=(sum_j B_ij²)_i and s=(sum_j B_ij³)_i. The signed coefficient divided by A₅=n⁵/(n)_5 is

    −(24/5) sum B_ij⁵ +8 sum_i r_i s_i − rᵀBr
    −2 sum_ij B_ij² (B³)_ij − (1/3) tr(B²) sum B_ij³.

Indeed e₅=p₅/5−p₂p₃/6. The two p₂p₃ blocks have 36, 72 and 12 Wick bijections with zero, one and two matches between the two-site factors. The mixed p₅ contractions have 120 bijections. These polynomial contractions hold for every centered real symmetric B. Put F≥||B||_F, eta≥||B||_op, Q≥n max_i r_i and K≥n max_ij |B_ij|. Use B_ij≤1/n for the fifth and cubic one-sided terms; s_i≥−Kr_i/n. Since B1=0, rᵀBr≤eta Q²/(4n) by the variance bound on [0,Q/n]. Also |(B³)_ij|≤eta Q/n by row Cauchy–Schwarz. Altogether an adverse bound divided by A₅ is

    [eta Q²/4+2eta Q F²+F⁴/3]/n + 8KQF²/n² + (24/5)F²/n³.

The checker takes the minimum with the earlier full diagram majorant in degree five. The cubic and quartic formulas from cutoff-200.md continue to apply. 
