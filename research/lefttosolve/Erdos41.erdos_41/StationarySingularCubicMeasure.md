# A stationary singular measure satisfying the cubic tangent constraints

There is an explicit random-tree construction with a deterministic realization of a nonzero singular Radon measure μ on (0,∞), extended to [0,∞) with no atom at zero, such that

- c r^{1/3} ≤ μ([0,r]) ≤ C r^{1/3} for all r>0.
- Every convolution consisting of three factors chosen from μ and its reflection is dominated by C times Lebesgue measure on the whole real line. The measure μ itself generally has infinite total mass.
- On any fixed compact shell separated from zero, designating one of the three input factors to lie in that shell gives finite energy with kernel 1/|t| at the output origin.
- The cubic-normalized dilation orbit is periodic in logarithmic scale. Uniform phase gives a probability law stationary under all positive dilations, including dyadic ones.

A fixed global scalar can make the triple-density bound as small as desired while preserving a positive cubic lower mass constant. The construction is a barrier for measures arising as hypothetical limits: it is a continuum measure and does not supply a B₃ set of integers.

## A shell with enough Fourier decay and forbidden difference intervals

Fix Q=4096, divisible by 8. Split every surviving interval into Q equal children. In each parent independently choose a uniform residue mod 8 and retain the 512 child positions in that class. Give children equal conditional mass. Let K⊆[0,1] be the resulting compact set. Its Lebesgue measure is zero since the level-n total length is 8^{-n}.

Shmerkin, *Salem sets with no arithmetic progressions*, Theorem 2.1, applies to the resulting probability measure τ. In his notation the branching bases M_n are the constant Q, L_n=Q/8, different parents choose independently, and every child index has retention probability 1/8. The limiting dimension parameter is log(512)/log(4096)=3/4. Fix once and for all p strictly between 1/3 and 3/8. Almost surely the integer Fourier coefficients satisfy |τ̂(m)|≤C(1+|m|)^{-p} by that theorem (choose σ=2p). Fix such a realization. The measure is nonatomic because a level-n cylinder has mass 512^{-n}. Multiplying τ by a nonnegative smooth cutoff compactly supported in (0,1) with positive integral against τ and normalizing gives the same decay at all real frequencies. In detail, for ξ=m+θ, |θ|≤1/2, the periodic extension of the cutoff times exp(−2πiθx) has rapidly decreasing Fourier coefficients uniformly over θ; convolve this sequence with the integer coefficients of τ. Translate the result by 3. Call the probability ν and F its support; F⊆3+K⊆[3,4].

The difference estimate is deterministic. Two distinct points of K first choose different children at a level l≥1. The child labels differ by a multiple of 8, between 8 and Q−8 in absolute value. The two fractional tails change this distance by at most one in level-l units. Hence

    |x−y| ∈ [7,Q−7] Q^{−l}.

Different surviving siblings have separated closed intervals, so a choice of nested addresses at boundary points does not invalidate the estimate. Translation and smooth restriction preserve it.

## The full signed convolution

Write R=Q^j, j ranging over all integers. Let ν_R be the pushforward of ν by x↦Rx and set

    μ = Σ_R R^{1/3} ν_R.

Its mass on bounded sets is finite by the geometric series at the origin. The shells are disjoint, lie in [3R,4R], and give the claimed two-sided cubic origin growth by bounding the scales of the first and last possible shells. The support is carried by a countable union of Lebesgue-null sets and the origin.

Take three shell scales sorted as R≥b≥a, and any choice of signs. Every possible signed output t from those three factors satisfies

    2a ≤ |t| ≤ 12R.

For a unique largest scale the largest input is at least 3R and the other two are at most 4R/Q each. If all three scales agree, a two-versus-one signed combination has modulus at least 6R−4R. If exactly two largest scales agree with equal signs the estimate is immediate. If those two signs oppose, their absolute difference is zero or belongs to [7,Q−7] R Q^{−l}. When R Q^{−l}≥a it is ≥7a, and when R Q^{−l}<a it is <a since the scales are integral powers of Q. The third input lies in [3a,4a]. This proves the lower estimate also in the cancellation case.

Let ε=p−1/3>0. Fourier inversion bounds the density of the weighted three-shell convolution by

    C(Rba)^{1/3} ∫_ℝ (1+R|ξ|)^{−p}(1+b|ξ|)^{−p}(1+a|ξ|)^{−p} dξ
    ≤ C' (a/R)^ε (a/b)^ε.

Indeed bound the first two factors by (R|ξ|)^{−p}(b|ξ|)^{−p}, and substitute s=a|ξ|. The integral of s^{−2p}(1+s)^{−p} is finite because 2p<1<3p. Each individual shell convolution thus has a bounded continuous density supported in the domain indicated above.

For t≠0 write d=log_Q(R/a), e=log_Q(b/a), with 0≤e≤d. For fixed d,e, any contributing largest scale R belongs to [|t|/12, |t|Q^d/2], giving at most d+2 possibilities. The total density, allowing permutations of the factors, is bounded by a constant times

    Σ_{d≥0} Σ_{0≤e≤d} (d+2) Q^{−ε(d+e)} < ∞.

Nonnegative summation justifies passage from finite shell families to the full convolution. Individual convolutions have no atom at zero. This proves global domination for all signs.

## Shell energy, interval estimates, and full scale stationarity

Fix a compact input shell [u,v] with 0<u≤v<∞. A factor meeting it comes from O_{u,v}(1) possible scales. For fixed d,e and the position of that factor in the sorted list, these choices fix all three scales. Since the largest scale is at least u/4, the smallest satisfies a≥(u/4)Q^{-d}. Integrating 1/|t| over 2a≤|t|≤1 gives O_u(1+d) per shell-density bound. The same convergent double series therefore proves finite critical energy for each designation and sign choice. Restricting a factor can only decrease this positive integral. Also μ(I)³≤(μ*μ*μ)(3I)≤3C|I| for any interval I, giving the elementary uniform cubic interval estimate.

For λ>0 define the normalized zoom by T_λ μ(E)=λ^{-1/3} μ(λE). The shell sum gives T_Q μ=μ. Taking μ' = T_{exp(s)} μ for s uniform in [0,log Q) gives a law invariant under every T_λ, since scaling acts by addition modulo log Q. The triple domination bound is invariant under this normalized scaling, as is the two-sided origin bound. Singularity and shell-energy finiteness are also preserved.

This realizes simultaneously singularity, all-scale cubic lower mass, bounded signed triple convolution, and finite local critical energy. Any proof of Erdős 41 through scaling limits must use an additional condition beyond these particular properties. In particular there is no step here for discretizing the measure with exact uniqueness of ordinary repeated triple sums.

Reference: Pablo Shmerkin, *Salem sets with no arithmetic progressions*, International Mathematics Research Notices 2017, 1929–1941, Theorem 2.1. https://arxiv.org/pdf/1510.07596
