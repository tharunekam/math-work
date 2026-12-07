# Single-rank small balls for arbitrary integer Sidon polynomials

Let A contain n distinct integer frequencies with unique unordered pair sums, and let each coefficient have modulus n^(−1/2). Write X(θ) for their Fourier polynomial, with θ uniform on the circle. For every 0<p≤1 there is an explicit η(p)>0 such that

    sup_(z∈C) P(|X−z|≤η(p)) ≤ p,    for every n≥2(1+ceil(16/p)).

No restriction on the diameter or on the gaps is needed. In particular every weak limit of such single-rank complex laws is nonatomic, and every weak limit of |X|² gives mass zero to zero. This last assertion is stronger at zero than the earlier bounded scalar test in [SingleRankSidonShiftGap.md](SingleRankSidonShiftGap.md). This proof does not give atomlessness at positive radius for arbitrary diameter.

## A quantitative local frame on the connected circle orbit

Set v(t)=(c_a e(at))_(a∈A)∈C^n and let U_h multiply coordinates by e(ah). Then ||v(t)||=1 and d(h,0)=||v(t+h)−v(t)|| does not depend on t. For 0<r≤1 and n≥2m, there are m shifts t_i with d(t_i,0)≤mr such that their Gram matrix has least eigenvalue at least

    λ = (r/(1024m))^(6·2^m).

Begin with v(0). Suppose k<m vectors v(t_i) of radius ≤(k−1)r have Gram lower bound λ_k≤1 and span V. A unit vector in V is a linear combination with coefficient ℓ¹ norm ≤K=sqrt(k/λ_k). Set τ=r/16 and L=(1+16/r)^(2k). For some h of d(h,0)≤r and some i, the distance of U_h v(t_i) to V is at least α=τ/[2(L+2)K].

For otherwise every such U_h moves a unit vector of V to distance at most Kα from V. The average over t of ||proj_V v(t)||² is exactly k/n by ordinary character orthogonality and constant coordinate magnitudes. There exists a point of the circle orbit at distance ≥1/√2 from V. Follow the continuous orbit from v(0) until its distance first equals τ. The entire traversed curve is in the τ-neighborhood of the unit ball of V (each projected vector has norm ≤1). A maximal r/4-separated set on this compact curve contains at most L points: their projections in the 2k-real-dimensional unit ball are r/8-separated, and the disjoint small-ball volume bound gives L. The balls of radius r/4 about these points cover the curve. Their intersections with the curve form a finite closed cover of a connected set; its overlap graph connects the two endpoints after they are adjoined. Thus one can move between endpoints in at most L+2 steps, each between actual orbit points of d-distance ≤r. Each such step increases distance to V by at most Kα, because projection to V has norm ≤1 and the translation is unitary. This contradicts the exit distance τ.

Add w=U_h v(t_i) as the next unit vector. If v(t_i) are columns of V₀, its projection has the form V₀ d with ||d||≤λ_k^(−1/2). For coefficients (c,t), the new squared norm is at least λ_k||c+t d||²+α²|t|², whereas ||c||²+|t|²≤2||c+t d||²+(1+2/λ_k)|t|². Hence the next Gram lower bound is at least λ_k α²/4. With b=r/(1024m) and L+2≤3(17/r)^(2k), this is at least b^(4k+4) λ_k². Starting at λ_1=1, the exponent at step m is bounded above by 6·2^m, using Σ_(k≥1)(4k+4)2^(−k−1)=6. The new shift has radius ≤kr. This proves the frame claim.

## The angular small-ball estimate

Put m=1+ceil(16/p), J=ceil(8m/p), δ₀=1. Recursively set

    r_j=δ_j sqrt(p)/(8m^(3/2)),     δ_(j+1)=(r_j/(1024m))^(3·2^m)/4

for 0≤j<J and take η(p)=δ_J. Successive radii decrease by at least a factor two. For any fixed z one of the disjoint annuli δ_(j+1)<|X−z|≤δ_j has probability ≤1/J. At this j choose the local frame for r_j and set E={|X−z|≤δ_(j+1)}. Each shifted copy X_i(θ)=X(θ+t_i) has the same marginal. On E the probability that |X_i−z|>δ_j is at most 4m²r_j²/δ_j² by Chebyshev, since ||X_i−X||₂=d(t_i,0)≤mr_j. The intermediate annulus for X_i has probability ≤1/J. By a union bound the cost over all i is at most m/J+4m³r_j²/δ_j²≤3p/16.

On the rest of E, the vector (X_i)_i is within √m δ_(j+1) of the constant vector z·1. Take an orthonormal basis of coefficient contrasts 1^⊥ in C^m, apply it to (X_i), and whiten the resulting Gram matrix. Its smallest eigenvalue is at least λ since restriction preserves the preceding frame lower. This gives m−1 trigonometric polynomials Z_l with orthonormal coefficient vectors on A, and jointly

    Σ_l |Z_l(θ)|² ≤ m δ_(j+1)²/λ ≤ m/16

on the retained event. For any orthonormal coefficient vectors the sum S=Σ|Z_l|² has mean m−1 and variance at most m−1. In fact the Sidon fourth pairings give E|Z_i|²|Z_j|²=1+1_(i=j)−Σ_a |u_ia|²|u_ja|². Hence P(S≤m/16)≤4/(m−1)≤p/4. This and the union-bound cost prove the small-ball statement, with room in the constants.

Taking logs twice in the recurrence shows η(p)≥exp(−exp(C p^(−3))) for an absolute C and 0<p≤1/2. The exact recurrence above suffices without evaluating that constant. The proof uses arbitrary centers before taking a weak limit. For example Portmanteau on open disks of radius η(p)/2 and arbitrary p shows that the limit has no point masses.

## Weighted rows and targets with finitely many frequencies

The result remains uniform for arbitrary coefficients with total squared norm 1 and max_a |c_a|²≤1/(2m). The only use of equal amplitudes was the average projection onto V. For general coefficients this is Σ_a |c_a|² ||proj_V e_a||² ≤ k max_a |c_a|² since the diagonal entries of a rank-k orthogonal projector sum to k. All other frame and moment computations remain valid. In particular any weak limit from a triangular array with maximum coefficient tending to zero has no complex atom.

More generally let P(θ)=Σ_(l=1)^L b_l e(k_l θ) be any target with distinct integer frequencies, including negative frequencies or zero, with Σ_l |b_l|²≤B². Fix p,L,B, take m=L+1+ceil(16/p) and require max_a |c_a|²≤1/(2m). There exists a positive η(p,L,B), independent of the target frequencies, coefficients, row and diameter, with P_θ(|X−P|≤η)≤p. This applies to fixed centers of bounded size, moving modulations and sparse Fourier predictors whose frequencies may lie in A. The preceding deterministic-center theorem is uniform even over unbounded centers.

For details put w(t)=(b_l e(k_l t))_l and use the orbit (v(t),w(t)), whose norm is at most R=sqrt(1+B²). Define its translation-invariant metric d_* as the Hilbert norm of the augmented differences. In the frame argument keep V as the span of the k first-coordinate vectors, and follow the continuous augmented orbit until dist(v(t),V)=τ. The path is in the τ-neighborhood of the radius-R ball of V⊕C^L and its r/4-separated net has cardinal at most N_k=(1+16R/r)^(2(k+L)). Orbit increments between net points have d_*≤r. Consequently at least one such increment moves one first-coordinate basis vector off V by at least α_k=τ/[2(N_k+2)sqrt(k/λ_k)]. Starting with λ_1=1 set λ_(k+1)=λ_k α_k²/4 for k<m to obtain a positive explicit lower frame eigenvalue λ_m(r) on d_*-shifts of radius mr. The translation acts unitarily on both coordinate blocks. The exit still exists since the first-coordinate projection average is at most k/(2m).

Use the same J and δ_0=1 as above, r_j=δ_j sqrt(p)/(16m^(3/2)), and

    δ_(j+1)=min(δ_j/2, sqrt(λ_m(r_j)(m−L)/(4m))).

Take one annulus with probability ≤1/J for |X−P|. The L² norm of each shifted difference of X−P is at most sqrt(2) mr, by Parseval separately on the two blocks and the triangle inequality; no disjointness between the two frequency sets is required. The union-bound loss for the m shifted copies is ≤m/J+8m³r_j²/δ_j²<p/4. For fixed θ the vector of their target values lies in the deterministic span of the at most L columns (e(k_l t_i))_i. Take m−L orthonormal contrasts perpendicular to that span and whiten the resulting first-coordinate Gram matrix. The near-target event has total contrast square ≤m δ_(j+1)²/λ_m≤(m−L)/4. Its probability is at most 4/(m−L) by the same Sidon fourth identity. Adding the preceding losses proves the claim.

The frame-exponent recurrence and scalar low-threshold arithmetic are checked in [SidonLocalFrame.lean](SidonLocalFrame.lean). The connected-orbit, probability and Fourier arguments above are paper proofs.
