# Pair-dependent orientations in sparse Gaussian agreement codes

Let A,B⊂Z[i] have equal finite positive cardinal n and N(a−b)≤X for all cross pairs, with X≥1. Let ℐ be a finite family of nonzero Gaussian integral ideals of norm at most D such that every cross difference lies in their union. The ideals may use different orientations at different split primes, and the covering ideal is allowed to vary with the pair. Define

    b₀=Σ_{I∈ℐ} 1/NI,       b₁=max_λ Σ_{I∈ℐ: λ|I} 1/NI,

where the maximum is over Gaussian prime ideals, and prime-ideal divisibility has its ideal-factorization meaning. If b₀<1, then

    (1−b₀)n ≤ C (√X+D)² b₁.

This bound uses individual ideal norms, with no dependence on the product or lcm of the moduli. In particular the period can exceed the physical box by arbitrarily large factors.

## Fourier proof

For I=(g), the indicator function of I has Fourier expansion with uniform coefficient 1/NI on the NI characters trivial on I. With the lattice pairing (z,ξ)↦exp(2πi Re(z conjugate(ξ))), those torus frequencies are exactly the Gaussian fractions w/conjugate(g) modulo Z[i]. A nonconstant such character has a nonunit reduced denominator δ dividing conjugate(g). Pick a Gaussian prime dividing δ; its conjugate λ must divide every ideal I contributing this same frequency. Hence the constant coefficient of the sum of all indicators is b₀ and each nonconstant coefficient is nonnegative and bounded by b₁, even when it can arise from many different moduli.

All distinct frequencies in this sum are Euclidean-torus separated by 1/D. Indeed if z/δ and z'/δ' are distinct modulo Z[i], then for every h∈Z[i] the Gaussian integer zδ'−z'δ−hδδ' is nonzero and has absolute value ≥1. Both reduced denominator norms are ≤D. Thus the sup-norm separation is at least 1/(√2 D), including near the boundary of a fundamental square.

Each color lies in a square of side 2√X by fixing a pin of the opposite color. For these frequencies the ordinary two-dimensional large sieve gives Σ_ξ|S_A(ξ)|²≤C(√X+D)² n and the same for B. A direct proof is in section 3 of the previously reviewed second-norm note, blob 140d50276456fa8613abd86d950be40f22b99d28. There the separation and side are comparable; in general take the sinc majorant at scale a sufficiently large constant times max(√X,D). Its Fourier support is narrow enough for the same duality proof.

Now each of the n² pairs contributes at least one to the sum of the ideal indicators. The constant term contributes b₀n². By Cauchy–Schwarz and the two large-sieve bounds, the nonconstant contribution is at most C b₁(√X+D)²n. Division gives the displayed bound.

## Full k-of-r agreement, with either split orientation allowed

Let ℘ comprise r split rational primes in [P,cP], with c>1 fixed. Assume 1≤k≤r and that at least k distinct p∈℘ divide the norm of every cross difference. Write 𝒟 for all k-element products of the primes and D=max𝒟. For a scalar generator d put all 2^k Gaussian ideals above it in ℐ. If p divides the norm, one of the two primes above p divides the Gaussian difference, even if it is divisible by both. The union of these ideals therefore does cover every pair. Write

    E=Σ_{d∈𝒟} 1/d .

We have b₀=2^k E ≤(2r/P)^k/k! = o(1) as P→∞, uniformly for k≥1, because r≪_c P/log P. For either orientation above p,

    b₁(p)=2^(k−1) Σ_{d∈𝒟:p|d} 1/d ≤ 2^(k−1) (ck/r) E.

For the last inequality every k-subset containing p can swap p for any of its r−k missing primes. A weight ∏(1/q) can change by at most a factor c in a swap. Each resulting k-subset without p has exactly k reverse swaps. Thus its complement's total weight times ck dominates r−k times the weight containing p. The case k=r is immediate.

Consequently, if D≤C₀√X and k·2^k≤C₁r with fixed constants, the code size obeys n≪X E. The positive scalar envelope of represented integers ≤X divisible by at least one d has size at least c' X E/√log(2X): prune the cofactor to be coprime to ℘, which loses O_c(1/√log P) uniformly by the exact-union argument in blob 161e73cf1b2811be679919da16e57d217e35bafd. Thus this actual union cannot furnish an o(n/√log n) certificate at polynomial height X in n, even with pair-dependent conjugate orientations and incomplete CRT periods. Extra restrictions on which values the points actually realize are not controlled by this inequality.

For a smaller collection of witness subsets, the primary b₀,b₁ estimate still applies verbatim and gives the same conclusion when b₀≤1−c₀, D≪√X and b₁≪Σ_d1/d. It applies as well to prescribed subsets of orientations, with the actual ideal collection used in the definitions. High concentration on a single Gaussian prime, individual generator norms much larger than √X, and broad multiscale alphabets can all fall outside this corollary.

All of the estimates above are ordinary mathematical proofs, with no assertions about arbitrary planar configurations or novelty.
