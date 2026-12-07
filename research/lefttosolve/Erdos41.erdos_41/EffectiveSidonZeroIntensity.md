# Effective moving-rank small-ball bound at zero on Sidon rows

Let a₁,…,a_(2M) be distinct integer sites forming any Sidon set, in any order. Put F_k(θ)=Σ_(i≤k)e(a_iθ) for uniform θ on the circle and Y_k=|F_k|²/k. For each integer u≥2 put

    J=4096u²,   S=2⁴²u⁷,   η=S^(−J−1).

Whenever M≥η⁻¹,

    M⁻¹ Σ_(M≤k<2M) P(Y_k≤η) ≤ 1/u.

This applies to any consecutive block after resetting its start index, irrespective of all physical site heights. It gives an asymptotic upper O(sqrt(log log(1/x)/log(1/x))) on the averaged probability at intensity threshold x as x↓0 after M→∞, using consecutive integer u and monotonicity. The bounds below use only pair-sum uniqueness; no sixth moment is required.

## A common annulus and enough well-spaced ranks

Suppose the average exceeds 1/u. At least M/(2u) ranks then have P(Y_k≤η)≥1/(2u). For each such k one of the J disjoint annuli (S^jη,S^(j+1)η], 0≤j<J, has mass at most 1/J. Pigeonhole a common annulus (r,Sr] on at least ρM ranks, ρ=1/(2uJ). Each selected rank still has probability ≥1/(2u) below r.

Take K=1024u², q=Sr/(256u) and H=⌊qM⌋. Here r≥η, Sr≤1/S, M≥η⁻¹, and the parameters ensure H≥qM/2 and ρ qM/4≥2K+2. Indeed ρ qM/4≥S/(2¹⁰u·2uJ)=2¹⁹u³. Partition the M-rank block into intervals of at most H consecutive ranks. There are at most 2M/H such intervals, so one contains B≥ρH/2≥ρqM/4 selected indices. In their increasing list choose the first and then every ⌊(B−1)/K⌋th index to obtain k₀<…<k_K, with k_K−k₀≤qM and each d_i=k_i−k_(i−1)≥ρqM/(8K). For B≥2K+2, the integer step is at least B/(2K) (partition B by quotient and remainder).

## The conditional second moment cannot disappear

Let A={Y_(k₀)≤r}. For any chosen k_i the event A and Y_(k_i)>Sr forces

    |F_(k_i)−F_(k₀)| ≥ (√S−√2) √(Mr) ≥ (1/2)√(MSr).

The fourth moment of this block increment is at most 2(k_i−k₀)². Markov therefore gives probability at most 32q²/(Sr)²=1/(2048u²). Adding the low annulus, P(A and Y_(k_i)>r)≤1/J+1/(2048u²)<1/(1024u²). At either endpoint of one increment, the union of exceptional events has probability at most 1/(512u²).

For D_i=(F_(k_i)−F_(k_(i−1)))/√d_i, if both neighboring intensities are ≤r, then

    |D_i|² ≤ 8Mr/d_i ≤ 64K r/(ρ q) = 2¹⁴uK/(ρS) = 1/(32u).

The exceptional part of E[1_A|D_i|²] is at most 1/(16u) by Cauchy–Schwarz and E|D_i|⁴≤2. Thus the whole conditional second moment averaged over all i is at most 3/(32u).

Disjoint blocks give E|D_i|²=1, E|D_i|²|D_j|²=1 for i≠j, by the two Sidon pairings. Hence the L² norm of K⁻¹Σ_i(|D_i|²−1) is at most K⁻¹ᐟ²=1/(32u). Testing against 1_A gives average E[1_A|D_i|²]≥P(A)−1/(32u)≥15/(32u). This contradiction proves the bound.

The quantitative conclusion concerns angular proximity to zero. The companion `SidonSmoothRankLevels.md` proves qualitative uniform concentration decay for arbitrarily moving target intensities without this explicit rate. `FourierBlockPairing.lean` checks the underlying disjoint pairing logic; the parameter constants and finite joint histogram examples are independently replayed by `verify_rank_block_pairing.py`.

## Any angle-dependent center

The proof works verbatim for Y_k=|F_k−T(θ)|²/k with an arbitrary measurable complex T chosen with full knowledge of the sites, the time window and the angle. The center cancels in every difference F_j−F_i, and the conditional quadratic variation calculation already permits arbitrary angular events. In particular

    E_θ sup_(z∈C) M⁻¹ #{M≤k<2M : |F_k(θ)−z|≤sqrt(η M)} ≤ 1/u.

For measurability one can choose a maximizing center from the finite collection of the observed points and pairwise circle-intersection points (or use approximate maximizers over rational centers with a slightly enlarged radius). This yields effective diffuse time occupation even for a center chosen separately at each angle. To infer the analogous almost-sure atomlessness of the time occupation of continuous Sidon path limits on any compact rank-time interval, start with a smaller radius, use a slightly larger radius after uniform path convergence, apply the finite inequality, and then send u to infinity. Finite coverings by proportional rank windows handle general intervals away from zero. Choosing T as the earlier-row Fourier sum, a fixed old-block signed closure, or a phase-shifted earlier-row profile is permitted without any independence.

