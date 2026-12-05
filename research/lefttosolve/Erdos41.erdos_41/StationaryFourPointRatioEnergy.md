# Pair-cloud energy and four-point chord ratios for stationary B₃ tangents

Under the positive lower cubic density counterexample hypothesis, let μ be typical for any dilation-stationary tangent law as in [StationaryTangents.md](StationaryTangents.md). Let all vertex measures below be compact positive-shell restrictions of measures in the same full-measure collection. They may come from distinct tangents.

**Pair-cloud endpoint.** Every signed pair convolution α*β or α*~β has finite 5/6-energy. For restrictions of a typical individual tangent on a fixed compact shell the estimate is integrable over the stationary law.

**Four-point ratios.** Restrict the oriented denominator chord x=u−v to any compact interval [a,b]⊂(0,∞). For any four vertex measures, the law of (z−y)/(u−v) on this restriction has a density in H^h(R) for every 0≤h<1/12. In particular this full, untrimmed chord-ratio density is in L^p for every 1≤p<12/5. If the measure of the point y already satisfies a uniform 2/3-Frostman bound, the endpoint h=1/12 itself is valid. The analogous three-point ratio (z−y)/x for a vertex denominator has a density in every L^p, 1≤p<2, without trimming the angular measure.

## Interpolating signed triple capacity and pair energy

Let λ be one vertex restriction. The finite-integer signed capacity inherited by the tangent gives λ*λ*~λ≤2 dx, with total mass λ(R)^3. Thus the signed density is square-integrable and

    ∫ |λ̂(ξ)|⁶ dξ ≤ 2λ(R)^3.

From the stationary critical shell energy we already have ∫ |λ̂(ξ)|²|ξ|^(−1/3)dξ<∞. Cauchy–Schwarz gives

    ∫ |λ̂(ξ)|⁴ |ξ|^(−1/6) dξ
      ≤ (∫ |λ̂|⁶)^(1/2) (∫ |λ̂(ξ)|² |ξ|^(−1/3)dξ)^(1/2).

This is precisely the Fourier expression for the 5/6-energy of λ*~λ, up to the normalization of the Riesz kernel; the pair sum has the same squared Fourier modulus. The sixth moment is uniformly bounded on a compact shell and the critical vertex energy is integrable over its invariant law. For two different vertex measures, apply Cauchy–Schwarz once more to the product of their squared Fourier moduli. Positive restrictions of the resulting pair measure retain finite 5/6-energy.

## Full ratio density with a fractional derivative

Let D be the restricted positive denominator-chord measure. Its 5/6-energy is finite. Let β be the measure for z and γ the measure for y. The projective image η of D(dx)β(dz) under (x,z)↦(1/x,z/x) now has finite 3/2-energy. Indeed finite energies of exponents u and v give product energy u+v, by the bound |(x−x',z−z')|^(−u−v)≤C|x−x'|^(−u)|z−z'|^(−v), and the projective map is bi-Lipschitz on the relevant compact set.

For a direction measure σ of Frostman exponent t and unit-energy-coordinate projections π_y(w,v)=v−yw, the tube argument in [StationaryRatioProjectionDependence.md](StationaryRatioProjectionDependence.md) yields

    ∫ ‖(π_y)_#η‖²_(H^h) dσ(y) ≤ C C_σ [η(R²)²+I_(2+2h−t)(η)].

Here y runs in a bounded interval and C_σ may include its total mass. For completeness insert (1+|r|)^(2h) into the earlier line-measure Fourier integral. On a ball B(ζ,R) with |ζ|>2R, the weighted line measure is bounded by C C_σ R^(1+t)(1+|ζ|)^(2h−t), since the radial parameter is comparable to |ζ| there. On larger balls use the elementary mass estimate O((1+|ζ|+R)^(2h) R σ(R)). Convolution with a rapidly decreasing kernel gives a bound C C_σ(1+|ζ|)^(2h−t). Smoothing the Fourier transform exactly as before gives the asserted energy estimate. The inhomogeneous Sobolev norm differs from this weighted radial expression by bounded factors under the bounded changes of projection normalization.

For t=2/3 we may take h=1/12 exactly because 2+2h−t=3/2. To obtain untrimmed estimates for the full γ, decompose into dyadic level sets of its 2/3-potential. Write γ_j for a piece with potential ≤2^j, j≥0, and m_j for its mass, combining low levels into j=0. Then m_j≤C 2^(−j) and γ_j is 2/3-Frostman with constant O(2^j). For 0<θ<1 it is also t=2θ/3-Frostman with constant O(m_j^(1−θ) 2^(jθ)), by interpolating the bound on its total mass with its Frostman ball bound. Given h<1/12, choose θ<1 close enough to one that 2+2h−t≤3/2. Cauchy–Schwarz in γ_j and the weighted projection estimate give for its mixture density g_j

    ‖g_j‖_(H^h) ≤ C m_j^(1−θ/2) 2^(jθ/2) ≤ C' 2^(−j(1−θ)).

The resulting series converges in H^h. In one dimension Sobolev embedding and the fixed compact support give the stated L^p range. For a vertex denominator η has finite 4/3-energy; at h=0, t=2/3 the same pieces have ‖g_j‖_2≤C(m_j2^j)^(1/2)≤C, while ‖g_j‖_1≤C m_j. Interpolating at any p<2 and summing the geometrically decaying bounds proves the three-point assertion.

## The distinguished multiplier for actual four-site near-parallelograms

Take the same nonzero positive chord measure D from two independent pairs of vertices in the same shell. Put ρ=(log)_#D. The law of log((z−y)/(u−v)), restricting both positive chords to [a,b], is exactly ρ*~ρ. The previous ratio proof still applies after restricting the numerator to the *same* chord interval: the resulting ratio law is absolutely continuous by domination. For the additional smoothness of this **sharp numerator restriction**, use a smooth numerator cutoff instead, as described below; domination alone does not preserve fractional derivatives.

For the sharp symmetric restriction the triangular approximate identity gives the exact limit

    lim_(ε↓0) ε^(−1)∫(1−|log((z−y)/(u−v))|/ε)_+ dD(z−y)dD(u−v)
        = ∫ |ρ̂(ξ)|²dξ ∈ (0,+∞].

Indeed the Fourier transform of the normalized triangular kernel is sinc²(πεξ), which tends to one pointwise and is nonnegative and bounded by one. Fatou covers the infinite case, dominated convergence the finite case. Thus four-point near-parallelograms have a strictly positive limiting triangular density at multiplier 1. In contrast the same-realization triple ratio (z−y)/x has o(ε) mass on the ε-window at 1 by the stationary critical cross-energy. Both assertions concern the actual macroscopic distributions of configurations; exact integer pair-difference coincidences still obey Sidon uniqueness.

For a smooth restriction χ∈C_c^∞((0,∞)) on both chords, let D=χ(z−y)d(β⊗β) pushed to z−y, where χ≥0 and the mass is nonzero. Applying the above projection estimate to the numerator with cutoff χ(z−y) costs no regularity: expand χ via its absolutely integrable Fourier transform as a superposition of factors exp(2πiτz)exp(−2πiτy). The weighted η now has its energy bounded by the positive total variation envelope D⊗β, and the directional average may use the unsigned γ in Cauchy–Schwarz. The estimates are independent of τ and can be integrated against |χ̂(τ)|. The weighted compact ratio distribution lies in every H^h, h<1/12; the smooth change to log preserves these Sobolev norms on the compact positive support. This proves ∫(1+|ξ|)^(2h)|ρ̂(ξ)|⁴dξ<∞. A double ratio of independent such chord ratios therefore has a continuous density in log coordinates, Hölder of every positive order below 1/6 and strictly positive near zero: it is the autocorrelation of the nonzero L² log-ratio density. This last distribution concerns eight vertices.

These estimates do not assert a pointwise lower bound for chord ratios from two predetermined disjoint blocks, or a four-term integer collision. The unrestricted root remains open. This is a mathematical analytic checkpoint, not a Lean certificate.
