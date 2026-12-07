# Simultaneous moving Fourier differences and adaptive hyperplanes

Fix d≥1. Choose d disjoint ordered streams of 2M sites each from a common integer Sidon set. Write F_l(k,θ)=Σ_(i≤k)e(a_li θ). Choose arbitrary measurable complex weights c_l(θ) with max_l |c_l|=1 pointwise, and any measurable real T(θ). These functions may depend on all the streams and the full observed angular path. For

    H_k(θ)=Re Σ_l c_l(θ) F_l(k,θ) − T(θ),
    J=4096d⁴u²,   S=2⁴⁴d¹²u⁷,   η=S^(−J−1),   M≥η⁻¹,   u≥2,

one has M⁻¹Σ_(M≤k<2M) P(|H_k|²≤ηk)≤1/u. There is no gap or independence assumption on the marked weights or the target. Fixed old Fourier sums, normalized old difference transforms, and factors e(bθ) implementing arbitrary integer shifts may all serve as marks. The maximum-norm normalization keeps at least one unit of squared amplitude pointwise. Without a lower control of Σ|c_l|² even the identically zero observable would be possible.

In particular at each angle choose the real affine hyperplane in C^d which captures the most prefix points within the displayed tolerance (with the same normalization of its normal). The upper persists for the expected maximal proportion, when the common tolerance is sqrt(ηM). One can take measurable approximate maximizers on a countable dense family of normalized normals and offsets, with the tolerance enlarged arbitrarily slightly before applying the bound. For an exact maximizer, the finite union of closed data-fit conditions on a compact set of normals and bounded offsets admits measurable selection. As the tolerance decreases this yields almost-sure vanishing time occupation of every real affine hyperplane in each simultaneous continuous path limit, allowing the hyperplane to be chosen separately from each realized path.

## Quadratic variation tested by adapted marks

Given disjoint increments in rank of lengths m_i>0, put W_il=(F_l(k_i)−F_l(k_(i−1)))/√m_i. All site blocks across (i,l) are mutually disjoint. Sidon pair uniqueness gives the normalized squared-increment identities described in `SidonSmoothRankLevels.md`. The L² norms of averages of products W_il W_im and W_il conjugate(W_im) are ≤1/√K for l≠m. When l=m the centered conjugate product has bound 1/√K and the nonconjugate product √(2/K).

For W_i=Re Σ_l c_l W_il, expand the square into one half the modulus square plus one half the real part of the complex square. For every angular event A, the triangle inequality and |c_l|≤1 imply

    | K⁻¹ Σ_i E[1_A W_i²] − (1/2)E[1_A Σ_l |c_l|²] | ≤ 2d²/√K.

The pointwise leading sum is at least one. Also E|W_i|⁴≤2d⁴ by the L⁴ triangle inequality. For any arbitrary rank interval of length h the corresponding unnormalized increment has fourth moment ≤2d⁴h². Every bound remains valid for c_l depending on the full path because each coefficient is the same across the increments in the time window and is bounded before applying Cauchy–Schwarz.

## Explicit constants

Repeat the annulus and rank selection of `EffectiveSidonZeroIntensity.md` for |H_k|²/k. If the assertion fails, some r≥η with Sr≤1/S has mass ≤1/J in (r,Sr] on ≥ρM ranks with P(|H_k|²/k≤r)≥1/(2u), where ρ=1/(2uJ). Put K=4096d⁴u² and q=Sr/(256d⁴u). Use a rank window of length ≤qM to select K+1 of these ranks with spacings m_i≥ρqM/(8K): the guaranteed number ≥ρ qM/4 is at least S/(1024d⁴u·2uJ)=2²¹d⁴u³, enough for the integer spacing proof.

Let A be the starting small event. At any later selected endpoint on A, missing the small region can only use the low annulus or a displacement of size ≥sqrt(MSr)/2. Markov with the fourth moment 2d⁴(qM)² shows the combined probability ≤1/J+32d⁴(q/(Sr))²<1/(1024d⁴u²). Two neighboring exceptions cost ≤1/(16u) in the conditional normalized second moment by Cauchy–Schwarz. Where neither occurs, W_i²≤8Mr/m_i≤64Kr/(ρq)=1/(32u). Thus the average E[1_A W_i²]≤3/(32u). The marked quadratic variation bound gives the opposite lower bound 1/(4u)−2d²/√K=7/(32u). This proves the claim. The scalar parameter multiplications are independently checked in the companion native verifier.

The argument rules out a persistent near-linear relation between normalized marked Fourier blocks. A nonzero radial drift is a nonlinear correlation and may coexist with these restrictions. Thus the marked estimate supplies a necessary property of all cubic-bounded B₃ candidates while retaining unconditional validity on the larger class of Sidon arrays.

