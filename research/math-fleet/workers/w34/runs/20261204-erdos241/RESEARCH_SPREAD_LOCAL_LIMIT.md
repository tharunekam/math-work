# A uniform local central limit estimate on the residue-spread class

Worker w34, Erdős 241, December 5, 2026 UTC. This is an auxiliary consequence of RESEARCH_UNIFORM_SECONDARY_GAP.md. Repeated addition is permitted in kA. It gives bounded-order central coverage with plentiful disjoint representations on the family sufficient to test the conjecture.

There are absolute N₀,K,c,C>0 with the following property. Suppose A⊆[1,N] is B3, N≥N₀, m³≥N for m=|A|, and each residue class of each modulus q≥2 contains at most 4m/5 elements of A. Write a₀ and σ for the mean and standard deviation of a uniform label. Then σ≥cN. For every k≥6 and integer n, with p_k(n) the probability that k independent labels sum to n,

    |σ√k p_k(n) − (2π)^(−1/2) exp(−(n−ka₀)²/(2kσ²))|
       ≤ C/√k + 6√k (0.994)^(k−6).                                       (1)

In particular for every fixed k≥K, all integers n with |n−ka₀|≤σ√k have at least c m^k/(σ√k) ordered representations. For k≥K+2 with k²/m sufficiently small, a positive fraction have all labels distinct, and one can select at least c m/k² representations having disjoint sets of labels.

## Fourier estimates

Write F(θ)=E exp(2πiθX). The preceding manuscript gives |F(θ)|≤κ=0.994 whenever N||θ||≥1/2, uniformly for all sufficiently large N in this class. Otherwise select an offending sequence. The elementary cubic bound gives a subsequential limit of m³/N in [1,12], contradicting its stronger limsup coefficient. At θ=1/(2N), the real part of the centered characteristic function is at least 1−π²σ²/(2N²), giving σ²≥2(1−κ)N²/π². The span gives σ≤N.

For |θ|≤1/(2N), let X′ be an independent copy. On the entire support |θ(X−X′)|≤1/2. Using 1−cos(2πt)≥8t² in this interval gives 1−|F(θ)|²≥16σ²θ² and hence |F(θ)|≤exp(−8σ²θ²). On the complement, B3 and character orthogonality give ∫₀¹|F|⁶=(6m³−9m²+4m)/m⁶≤6/m³. The normalized contribution of the complement to Fourier inversion for p_k is thus at most 6σ√k κ^(k−6)/m³≤6√k κ^(k−6).

## Inversion on the principal arc

Change variables to t=2πσ√k θ and let φ(v)=E exp(iv(X−a₀)/σ). Here |(X−a₀)/σ|≤1/c, and the principal arc corresponds to |t|≤πσ√k/N. On this arc, |t|/√k≤π. Taylor's formula and the bounded standardized third absolute moment give

    |φ(t/√k)−exp(−t²/(2k))| ≤ C |t|³/k^(3/2),

including the zero argument. For the real Gaussian factor use |e^(−s)−1+s|≤s²/2 for s≥0 and absorb the extra power of |t|/√k using its upper bound π. Both characteristic factors have modulus ≤exp(−c₁ t²/k) there by the principal arc estimate, for an absolute c₁>0. The telescoping difference of their kth powers is at most C |t|³ exp(−c₁t²/2)/√k. Integrate this on the principal arc. The omitted Gaussian tail begins beyond πc√k, so is O(1/√k) uniformly. Fourier inversion of the Gaussian then proves (1) with constants independent of n and of the array.

## Distinct and disjoint representations

Choose K so that the bound in (1) is smaller than half the minimum of the standard Gaussian density on [−1,1] for all k≥K. This gives the central lower bound, and the same inequality gives a global upper bound C m^l/(σ√l) on the number of ordered l-term representations at every integer when l≥K. If positions i and j agree in a k-term representation, fix their common label and count the remaining k−2 positions. Summing over labels and pairs of positions gives at most C k²m^(k−1)/(σ√(k−2)) repetitions. Relative to the central lower bound this is O(k²/m). Each individual label belongs to at most C k m^(k−1)/(σ√(k−1)) ordered k-representations. Greedily choose a distinct-label central representation and discard all representations meeting its at most k labels. The initial count and the per-choice removal bound give the asserted disjoint family.

The argument is the usual characteristic-function proof of a lattice local central limit theorem with uniform constants supplied here by B3 and residue spread. Vsevolod F. Lev's paper “Consecutive Integers in High-Multiplicity Sumsets” concerns the more general question of long progressions in iterated sumsets; this calculation also specifies the location and the number of representations. The coefficient-one upper bound still requires a restriction at order three. Lev's paper is available at https://math.haifa.ac.il/seva/Papers/BLInts.pdf .
