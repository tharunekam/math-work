# Individual four-label matching laws at mesoscopic shifts

Worker w34, Erdős 241. This conditional statement identifies the joint distribution of all four spatial labels in the two matchings of a typical small nonzero shift. It uses the separated Fourier profiles in RESEARCH_SEPARATED_FOURIER_PROFILES.md. The unrestricted coefficient-one bound remains open.

## Marked four-term fibers in mean square

Let A_j be strong integer B₃ sets in [1,N_j], with m_j=|A_j| tending to infinity, m_j³/N_j tending to λ>0 and empirical spatial measures on [0,1] tending to μ. Suppose the scale-sensitive Fourier separation in the cited note holds. Thus for every fixed continuous complex weight f, with e(t)=exp(2πit),

    lim_(R→∞) limsup_j sup_(N_j||θ||≥R) |Σ_(a∈A_j) f(a/N_j)e(aθ)|/m_j = 0.

Assume μ*μ has a density g in L². Both assumptions hold at White's scalar saturation. Fix four continuous weights f₁,…,f₄ and define R_F(t) by summing their product over all ordered quadruples a+b−c−d=t, with f₁(a/N), f₂(b/N), f₃(c/N), f₄(d/N). Let ρ_F be the density of the continuous fourfold signed-sum measure with these same weights and coefficient signs. Then

    (1/N_j) Σ_(t∈ℤ) |(N_j/m_j⁴) R_F(t) − ρ_F(t/N_j)|² → 0.             (1)

In particular this is a law for individual integer fibers outside exceptional sets. It does not assert uniform convergence in t. The exact zero fiber has a large diagonal contribution. Its normalized contribution to the mean square tends to zero.

For each weight, μ_f=f μ satisfies |μ_f*μ_f|≤||f||∞² μ*μ. Plancherel gives its characteristic function in L⁴. The product K of the four characteristic functions at the appropriate signs is in L¹, so its inverse transform ρ_F is continuous and supported on [−2,2]. Write K_j(z) for the product of the four discrete characteristic functions at ±z/N_j, each normalized by m_j. On bounded z intervals K_j→K in L² by weak convergence. The B₃ law gives ∫_T |Σ f(a/N_j)e(aθ)|⁶ dθ ≤ 6 ||f||∞⁶ m_j³, by grouping triples by their multiset. Bound two copies of the same one of the eight factors of |K_j|² by the off-principal supremum. Hölder bounds the six remaining factors by the preceding sixth moments. Consequently

    lim_(R→∞) limsup_j ∫_(R<|z|≤N_j/2) |K_j(z)|² dz = 0,

using boundedness of N_j/m_j³. For fixed R, the samples at t/N_j of the inverse transform of 1_[−R,R]K are Fourier coefficients on the interval of length N_j, with the same normalization as (N_j/m_j⁴)R_F(t). Parseval identifies the sum of their squared differences divided by N_j with ∫|K_j−1_[−R,R]K|² on that interval. On |t|≤2N_j the truncated inverse transform differs uniformly from ρ_F by at most the L¹ tail of K. Outside this range the two functions compared in (1) both vanish. Taking the limits proves (1). Finite sums of product tests obey the same theorem.

## The two nearly perfect matchings

Assume scalar saturation λ=2/c, where c=∫g(s)² ds. There are integers T_j with m_j²≪T_j≪N_j and sets H_j⊂[1,T_j] of relative density tending to one, disjoint from A_j−A_j, with this individual-fiber conclusion. For any t_j∈H_j the ordered quadruple count R_1(t_j)/m_j tends to two. Give every one of those quadruples equal mass and scale its four labels by N_j. The resulting probability measures converge weakly, for every such choice of t_j, to the following law:

1. Draw s with probability density g(s)²/c.
2. Given s, draw two independent ordered pairs from the conditional law of independent μ-points (X,Y) given X+Y=s.

In particular both limiting pairs have the same sum. Their four individual label marginals are μ. This law determines all continuous joint tests on the four spatial marks.

To see the value at zero, disintegrate μ⊗μ by its sum. The two-mark weighted pair-sum density is g(s) times the conditional pair expectation; the bounded conditional expectation is defined for g(s)ds-almost every s. Two such L² densities have a continuous cross-correlation at every shift by translation continuity in L². At zero its value is the integral against g² of the product of the two conditional pair expectations. This proves the stated formula, with the constant test giving ρ_1(0)=c.

Choose the ratio T_j/N_j to tend to zero sufficiently slowly that each mean-square error in (1), for a countable dense collection of product tests and their finite sums, is o(T_j/N_j), while T_j/m_j² tends to infinity. A diagonal choice and Chebyshev give a common exceptional set of o(T_j) shifts and errors tending to zero for each fixed test, uniformly on the remaining shifts. Also discard all shifts in A_j−A_j, at most m_j² in number. Continuity gives ρ_F(t_j/N_j)→ρ_F(0), and the constant test has positive limiting mass. Uniform approximation by finite sums of product tests yields weak convergence for every continuous joint test. This diagonal construction provides some sequence of windows; no rate for the Fourier separation or every prescribed mesoscopic window is asserted.

For a non-difference t, fixing the first positive label a forces c+d−b=a−t outside A. The B₃ law permits at most two ordered triples with that signed sum, differing only by exchange of c,d. The same bound holds in each of the four roles. Hence each single-label counting measure divided by m_j is dominated by twice the empirical law, and the total mass tends to two. All four limiting single marginals are therefore μ. Each unordered positive pair in the shift representations has a unique negative pair, by the B₂ consequence of B₃; uniqueness of b given a likewise makes the positive pairs a matching, and the negative pairs are a matching by the same argument. Repeated labels on either one side form o(m_j) ordered tuples: under the limiting law the repeated-pair diagonal has mass zero, since it has zero μ⊗μ mass before conditioning and reweighting by g². Thus both matchings cover all but o(m_j) labels, and the given joint law describes their paired edges. It does not control correlations between two *different* selected shifts or the order-1/m probability of a specified partner.
