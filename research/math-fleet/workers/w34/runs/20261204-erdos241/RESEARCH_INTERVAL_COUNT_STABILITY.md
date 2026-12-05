# Interval counts and residue characters at finite spatial scales

Worker w34, Erdős 241. We give a finite discrepancy inequality for actual integer B3 sets and their smoothed residue components. It also gives a rate on shrinking intervals under an explicit rate of approach to the scalar threshold. The argument uses the modular fourth-power remainder and Fourier inversion.

## Indicator functions of intervals

Let J be a real interval of length l>0. With Fourier phase exp(−2πiξx),

    ||1̂_J||_(4/3)^4 ≤ B l,      B=(8/π)^3.                            (1)

Rescaling gives l to the power one on the fourth-power side. At unit length |1̂_J(ξ)|≤min(1,1/(π|ξ|)); the integral of its 4/3 power is ≤2(1/π+3/π)=8/π. Hence for a finite signed or complex measure e supported in a bounded interval with I₄(e)=∫|ê|⁴ finite,

    |e(J)|⁴ ≤ B |J| I₄(e)                                            (2)

whenever the endpoints have no mass for |e|. To justify the pairing, smooth 1_J by a compactly supported probability approximate identity. Fourier Hölder and the unit multiplier bound give (2) uniformly; bounded convergence against |e| gives the stated conclusion for every such J. All applications below meet this endpoint hypothesis by non-atomicity of the smoothed measures and of the scalar optimizer. The latter follows since a probability atom would give an atom in its own autoconvolution of finite L² energy.

## Every residue character at once

Use the centered interval, normalized smoothed measures f_r, masses ρ_r, scalar minimizer γ, energy E and constant c from RESEARCH_MODULAR_SPATIAL_MOMENTS.md. Define

    Δ = q E(f) − c q E₄(ρ),        z_r(J) = f_r(J) − ρ_r γ(J).

Then for every interval J simultaneously,

    Σ_χ |Σ_r χ(r) z_r(J)|⁴ = q ||z(J)*z(J)||₂² ≤ 3 B |J| Δ.         (3)

The z_r can have either sign. Finite Fourier Plancherel gives the equality with counting norms. Taking a=0 in the quartic remainder gives Σ_χ I₄(Σ_rχ(r)(f_r−ρ_rγ))≤3Δ. Apply (2) separately at each frequency and sum. Replacing |J| by |J∩I| is allowed since all measures are supported in I. A singleton intersecting I contributes zero. In particular the principal spatial discrepancy alone is bounded by (3B |J| Δ)^(1/4). The amount already used by the residue energy c q E₄(ρ) is retained in the finite budget.

For a B3 set A of m≥2 labels in [1,N] and any positive multiple H of q, let L=N−1+H, v=(m−1)sqrt(q/(3mH)). The actual Δ is bounded by

    D_H=(2L/m³)[sqrt(1+v²)+v]² − c q E₄(ρ),                         (4)

by the established finite smoothed energy estimate. This upper bound is nonnegative even if the difference between a putative limiting and finite density has either sign. If δ=qm/N≤1 and H=q ceil(Nδ^(1/3)/q), it is at most (N/m³)[2+(213/16)δ^(1/3)] − c q E₄(ρ).

## Removing the smoothing for counts on integer intervals

Assume N≥2, and let μ_A be the empirical measure at the original locations (a−1)/(N−1)−1/2. Write s=H/L. Coupling each such point X to (1−s)X+sU, where U is uniform on I=[−1/2,1/2], gives the smoothed distribution Σ_r f_r within distance s pointwise. For every interval J⊂I of length l (including degenerate choices) we therefore have the finite estimate

    |μ_A(J) − γ(J)|
        ≤ 2s^(1/3) + [3 B (l+2s) D_H]^(1/4).                    (5)

Indeed sandwich the raw count between smoothed counts of the contraction and expansion of J by s, intersected with I. Inclusion or exclusion of boundary points does not matter on the smoothed side; the expansion can be closed and the contraction open in the coupling. The scalar minimizer in fact obeys γ(J')≤|J'|^(1/3) for every interval. To see this for positive length l' and mass t>0, restrict γ to J' to obtain a measure τ. Vary (γ+uτ)/(1+ut) for small positive and negative u. Its energy is minimal at u=0, giving ⟨γ*γ,γ*τ⟩=ct. Both convolution factors dominate τ*τ, so I₄(τ)≤ct. The probability τ/t is supported on an interval of length l', hence the definition and dilation law of c give I₄(τ)≥ct⁴/l'. The claim follows, including mass-zero and singleton cases. There is a stronger estimate for an interval contained in either closed half of I. By symmetry of γ, τ and its reflection τ̃ have disjoint supports up to their endpoint and satisfy τ+τ̃≤γ. The same variation gives I₄(τ+τ̃)≤2ct. Its autoconvolution has three nonnegative terms τ*τ, 2τ*τ̃ and τ̃*τ̃; the squared norms sum to 6I₄(τ) by Plancherel, and all cross terms are nonnegative. Hence t³≤l'/3 on every one-sided interval. For (5) the general estimate suffices. Each changed end strip has length at most s, so changing the γ interval costs at most 2s^(1/3). If the contraction is empty, the original interval has length at most 2s, and two strips still cover it. Apply (3) and (4) to the principal component on the expanded and contracted intervals. Formula (5) thus compares integer counts with the actual optimizer even when one endpoint of J coincides with a data point.

For an example of the scales, take q=1 and m³/N=2/c+O(N^(−2/9)) along N→∞. With the displayed choice of H both s and D_H are O(N^(−2/9)). The empirical distribution functions are within O(N^(−1/18)) of the minimizer uniformly. More locally, if l_N/N^(−2/27)→∞ then

    sup_{J⊂I, |J|≥l_N} |μ_A(J)−γ(J)|/|J| → 0.

The boundary term divided by l_N tends to zero. The other term divided by l_N is O((N^(−2/9)/l_N³)^(1/4)), since s=o(l_N). Thus this is a conclusion about the original unsmoothed labels on a moving spatial scale, under the displayed quantitative density hypothesis. It neither assumes a density for γ nor asserts the existence of arrays attaining the scalar bound.
