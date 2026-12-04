# The signed-sum core and a stationary cubic projection

For worker w34 / Erdős 241. Written finite/limiting analysis, not a Lean proof of the root. Nothing below proves that the limiting process cannot exist, or improves the published density bound.

## Statement

Let A_j be integer B3 sets in [1,N_j], m_j=|A_j|, N_j→∞, m_j³/N_j→λ in (0,∞). B3 means that two equal sums of three elements with repetitions have equal multisets. Pass to a subsequence on which μ_j=(1/m_j)Σ_a δ_(a/N_j) converges weakly to μ. Let S_j=A_j+A_j−A_j. Suppose [1,N_j] misses at most o(N_j) values of S_j. Then there exists a circular stationary complex process Z on the real line, with smooth sample paths, satisfying all of the following:

1. Its covariance is k(t−s)=∫e((t−s)x)dμ(x), where e(x)=exp(2πix). Its full fourth mixed kernel is

       E Z(s) Z(u) conj(Z(t) Z(v))
       = k(s−t) k(u−v) + k(s−v) k(u−t).

   Unbalanced moments of degrees at most four vanish by circularity. In particular E|Z|²=1, E|Z|⁴=2. The spectral measure of the coordinate process is supported on [0,1].

2. E|Z|⁶≤6. For Y(t)=(|Z(t)|²−2)Z(t), the stationary finite second-moment process Y has spectral measure giving zero mass to (0,1). Equivalently for every smooth multiplier φ compactly supported in that open interval, P_φY=0 almost surely; P_φ is time convolution with the inverse Fourier transform of φ. This is a projected equation and does not imply Y=0 pointwise.

3. For every finite family of continuous complex functions f_i on [0,1], define the filtered field Z_f from the L²(μ) linear extension of Z(t) corresponding to f(x)=e(tx). The exact second/fourth identities polarize to all these fields. For every real nonnegative polynomial P on complex n-space of total degree at most six, with highest degree-six part P_6 (zero if the degree is lower), one has the necessary inequality

       E P(Z_f1,...,Z_fn)
       + λ ∫_R E_U P_6(U v_1(z),...,U v_n(z)) dz
       ≤ E P(G_1,...,G_n),

   where v_i(z)=∫f_i(x)e(zx)dμ(x), U is an independent uniform circle phase, and G is a centered proper complex Gaussian vector of covariance E G_i conj(G_k)=∫f_i conj(f_k)dμ. Both terms on the left are nonnegative. Equivalently one can replace P by its circular average everywhere, and then the homogeneous part is balanced (3,3). This condition uses positivity of *all* real nonnegative polynomials of degree at most six, not just squares of cubics. It does not assert a Gaussian law for Z. The intermediate spectral mass that might disappear at frequencies outside the central arc is not assigned to Z.

At White's scalar threshold λ=2/c_*, the core hypothesis follows from the signed-triple cap and the first variation; c_* is the infimum of I₂(ν)=∫|ν̂|⁴ over probabilities on [0,1]. Thus this is a necessary condition at the threshold.

## Compact process and its fourth kernel

Write F_j(θ)=Σ_(a∈A_j)e(aθ). Let Θ_j be uniform modulo one, and U_j uniform on the unit circle independently. Set

       Z_j(t)=U_j F_j(Θ_j+t/N_j)/√m_j.

These processes are stationary and circular. Orthogonality of characters gives E|Z_j^(l)(t)|²≤(2π)^(2l) for each nonnegative l. Uniform mean-square Sobolev bounds on bounded intervals, Markov's inequality, compact Sobolev embeddings in one dimension and a diagonal tightness argument give a subsequential law on C-infinity_loc. Covariance converges by μ_j⇒μ. B3 implies B2 by padding with one element. Thus all ordered solutions a+c=b+d are the two pairings minus the repeated diagonal. In the fourth kernel their diagonal error is bounded by 1/m_j. Moreover E|Z_j|⁶=(6m_j³−9m_j²+4m_j)/m_j³≤6 by the B3 multiset count. Hölder gives uniform integrability of each product of at most four evaluations, so the claimed Wick fourth kernel survives the limit. Fatou gives the sixth bound; uniform integrability at degree six is not asserted.

For weighted sums replace each summand by f(a/N_j). Their degree-six moments are uniformly bounded in terms of sup|f| by B3 and the pairing count. Joint convergence with Z along a subsequence follows by tightness; the L² limit is intrinsic because linear combinations of e(tx) are uniformly dense on [0,1] and the mean-square error is exactly ∫|f−g|²dμ_j. This constructs all fixed finite families in (3); equivalently use a countable dense family and extend.

## Removing the central band from the cubic residual

Let a=1_A, g=a*a*ã, S=A+A−A and j=1_{2·A−A}, where 2·A means individual doubles, not A+A. The map (u,v)↦2u−v is injective on A². On A the signed fiber has 2m−1 ordered points. Outside A its ordered multiplicity is 0, 1 for repeated positives u=u, or 2 for distinct positives; its negative entry and unordered pair of positives are unique. Hence the finite identity

       g = 2·1_S − j + (2m−2)a,      |supp j|=m².

The coefficient sequence of (|Z_j|²−2)Z_j, apart from the phase U_j, the carrier e(xΘ_j) and the factor m_j^(−3/2), is 2·1_S−j−2a. Applying P_φ multiplies the x-coefficient by φ(x/N_j). Because φ is supported in (0,1), replacing this sequence by 2 on its support costs mean square O_φ((|[1,N_j]∖S_j|+m_j²)/m_j³)=o(1), by character orthogonality. The remaining deterministic smooth packet is, up to its constant phase and normalization,

       Σ_x φ(x/N_j) e(x(Θ_j+t/N_j)).

For fixed t this is O_φ(1/||Θ_j+t/N_j||) by summation by parts (uniformly bounded total variation), hence divided by m_j^(3/2) it tends to zero in probability. We do not claim convergence in mean square for the packet. Time convolution of the cubic fields passes to the weak process limit: truncate the convolution to a compact time interval for local continuity, then bound the L¹ tail by the Schwartz tail of the kernel times sup E|Y_j(0)|<∞. Thus P_φY(t)=0 almost surely at each fixed t. The spectral isometry yields ∫|φ|²dσ_Y=0; a countable family of tests covers (0,1). The coordinate spectral measure is μ by covariance.

## Why the hypothesis holds at scalar saturation

The signed identity gives the measure domination λ(μ*μ*μ̃)≤2 dx on the entire line (the exceptional terms have total mass O(m²)/m³). Write h for the density of the unscaled measure μ*μ*μ̃. At λ=2/c_*, White's inequality λI₂(μ)≤2 and the minimizing definition give I₂(μ)=c_*. Vary the minimizing μ toward any interior smooth probability density ν in I₂. Fourier expansion and Hölder give the first derivative 4(∫hν−c_*)≥0. Since h≤c_* a.e., h=c_* a.e. on (0,1). No full-support assumption or pointwise continuity of h is needed. Weak convergence, zero boundary mass of h dx, and the finite signed identity give |S_j∩[1,N_j]|/N_j→(λ/2)∫_0^1 h=1.

## Sixth-order positivity with the principal contribution reserved

For fixed continuous f_i use weighted Z_{j,f_i}(0). Circular averaging kills unbalanced moments. At degree (r,r), r≤3, the B3 property (padded when r<3) says all equal unweighted integer sums in the expansion are permutations. The repeated-coordinate corrections in the normalized expansion are O_f(1/m_j). Consequently the expectation of any polynomial of degree at most six converges for the finite arrays to its Gaussian Wick expectation; this does *not* identify sixth moments of the process limit.

Fix R. Restrict Θ_j to |Θ_j|≤R/N_j on the circle, writing Θ_j=z/N_j. There Z_{j,f_i}=U_j√m_j v_{i,j}(z), v_{i,j}(z)=∫f_i(x)e(zx)dμ_j. On bounded z, these converge uniformly to v_i. The change of variables, m_j³/N_j→λ and the strictly smaller growth of lower degrees give central contribution λ∫_{−R}^R E_U P_6(Uv(z))dz. On its complement the joint law still converges to (Z_fi) because the removed event has probability O(R/N_j). Nonnegative truncated polynomial tests and monotone convergence give the lower bound E P(Z_fi) there. Add, then take R→∞. The leading homogeneous part of a globally nonnegative polynomial is nonnegative, so the increasing integral has finite limit by the bound. This argument does not assume the central arc exhausts sixth-moment loss.

## Two genuine restrictions and the missing step

The finite-energy condition I₂(μ)<∞ implies that μ is nonatomic (otherwise μ*μ has an atom, contradicting its L² density). For Q_su(t)=Z(t+s)conj Z(t+u), the covariance of two centered translates of Q_su is a product of translated k and its conjugate by the fourth kernel. Its spectral measure is dominated by a constant times the image of μ⊗μ under subtraction and has no atom at zero. The mean ergodic identity, or expansion of the double time integral, therefore gives

       (1/T)∫_0^T Q_su(t) dt → k(s−u) in L².

This is an assertion about quadratic observables, not ergodicity of all observables. In particular a process consisting pathwise of a finite sum of distinct random plane waves cannot realize the kernel for nonatomic μ: applying the same time-average identity to smooth filters, its pathwise time-averaged squared spectral masses would give a finite atomic measure equal to the fixed nonatomic μ. Use one countable determining family of smooth filters and an almost-sure diagonal subsequence of the L² time-average limits (the finite-mode pathwise averages already converge along the full sequence).

A proper complex Gaussian stationary process with spectral measure μ would have, by Wick's six-variable identity, σ_Y=2(μ*μ*μ̃). At scalar saturation this has density 2c_*>0 on (0,1), contradicting the projected equation. Thus a hypothetical limit must be non-Gaussian despite matching every fourth mixed moment. Two isolated plane waves can satisfy the projected cubic equation without this fourth kernel: choose separate near-endpoint frequencies so that both outer sidebands fall outside [0,1], and squared amplitude 2/3 for each. Each in-band cubic coefficient is then twice the original.

No proof currently excludes a non-Gaussian stationary process with diffuse spectrum that obeys all three necessary conditions. In particular Gaussian sixth-moment reasoning, a half-line Szegő-projector classification, and a pointwise scalar replacement for the finite-band projection are not valid substitutes for the missing assertion.
