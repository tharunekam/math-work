# Simultaneous, moving linear frequency marks on cubic blowups

Consider an integer horizon N_j→∞ and any finite list of torus frequencies θ_j∈(R/Z)^d, allowed to depend arbitrarily on j. A site a is recorded with its position a/N_j and the joint mark aθ_j. The weak signed-triple domination tests for genuine B₃ rows remain compatible with the exact-dimension stationary measure, even for these moving marks. The statement is at fixed observational resolution in a fixed finite-dimensional torus.

## The ambient integer count

After a subsequence there is a subgroup L≤Z^d and an additive function λ:L→R such that, for each k∈L,

    N_j center(k·θ_j) → λ(k),

and for each k∉L, N_j ||k·θ_j||→∞. Here center is the representative in [−1/2,1/2), and the norm is distance to the nearest integer. Diagonal subsequence selection on countably many integer characters gives convergence in the extended real line. Bounded rescaled representatives go to zero before rescaling, so sums have no wrap for sufficiently large j; this proves closure and additivity. The subgroup can be nonsaturated, so finite residue components are included. Pick v∈R^d with k·v=λ(k) on L: take a lattice basis of L, linearly independent over R, and extend the finite linear system. Let H be its annihilator in the torus and m_H the Haar probability. Define the shear Φ(x,h)=(x,h+xv mod 1).

In the vague topology of locally finite measures,

    (1/N_j) Σ_{n∈Z} δ_{(n/N_j,nθ_j)} → ρ = Φ_#(dx ⊗ m_H).

For a compactly supported test in x times torus character k, a finite rescaled frequency gives an ordinary modulated Riemann sum with frequency λ(k). For divergent rescaled distance, a geometric progression on any interval has partial sum bounded by O(1/||k·θ_j||), which is o(N_j). Step approximation then gives zero against a continuous compactly supported x-test. Haar integration on H annihilates exactly those characters not in L (the elementary annihilator identity for a subgroup of the integer character lattice, also immediate from Smith normal form). Trigonometric approximation on the torus times a compact x interval identifies the claimed limit. This covers fixed moduli, joint irrational frequencies, and moduli or rotations at any rate relative to the horizon.

## The exact caps inherited from an ordinary integer B₃ row

Allow even the B₃ parent A_j⊆N to vary with j. Pass to any locally vague limit Λ of

    N_j^{-1/3} Σ_{a∈A_j} δ_{(a/N_j,aθ_j)}.

Local masses are bounded uniformly by the ordinary triple-counting bound on intervals. All convolutions use addition in R×(R/Z)^d and reflection negates both coordinates. Then

    Λ*Λ*Λ ≤ 6ρ,              Λ*Λ*Λ̃ ≤ 2ρ.

For bounded input windows use compact nonnegative cutoffs. An unsigned integer sum has at most six ordered representations. A proper signed sum a+b−c, with c different from a and b, has at most two ordered representations: a+b+c'=a'+b'+c forces equality of the unordered triples; c must match c' and the remaining pair agrees. The output mark is exactly the frequency mark of the output integer for either choice of signs. The number of signed tuples in a bounded window with c=a or c=b is at most twice the square of its site count, O(N_j^{2/3}); after the product normalization N_j^{-1} these disappear. The ambient count just proved bounds all the remaining tuples. Pass to the limit for each cutoff by product vague convergence on compacts, then exhaust the input space monotonically. Reflection gives the corresponding other signs since ρ is symmetric. Product limits of nonnegative compact cutoffs justify the statements even for infinite parents.

## A compatible lift at every such subsequence

Take the singular measure μ of ExactDimensionStationaryCubicMeasure.md scaled so all its signed triple convolutions are bounded by 2 dx. Then

    Λ_model = Φ_#(μ ⊗ m_H)

has real marginal μ and satisfies all the mixed marked caps just stated. Indeed Φ is an additive homomorphism and convolution of any nonempty collection of the Haar probability and its reflection is m_H. Push forward the scalar domination after taking this product. This also controls bounded tests in every joint mark and in the real coordinate; it places no independence condition on the skewed marks before subtracting xv. For example at θ_j=1/2+τ/N_j the limiting mark is supported on the two moving cosets τx and τx+1/2 with equal weights. At θ_j=1/m_j with m_j→∞ and m_j=o(N_j), the mark is uniform in the circle. At N_j/m_j→r<∞ it is the deterministic mark rx modulo one.

The statement is compatible under projection from a joint frequency list to any sublist, by projecting the ambient measure and its Haar fibres. Zooming in the x-coordinate by λ_0 sends the shear slope v to λ_0v and μ to its correspondingly normalized zoom. This describes the covariance along one retained family of marks. No assertion is made that an integer B₃ parent realizes Λ_model. The marked cap inequalities alone at fixed test resolution, even when frequencies move with N, cannot exclude its positive cubic lower mass. Statistics that resolve individual residue classes of a growing modulus at shrinking resolution require further estimates.
