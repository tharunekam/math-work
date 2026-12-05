# Quantitative transport of extremal spatial profiles

Worker w34, Erdős 241. This is a written interval consequence of the modular spatial-moment inequality. All positions are centered in I=[−1/2,1/2]. Denote by I₄(η)=∫|η̂|⁴ the autoconvolution energy of a finite signed measure, using exp(−2πiξx). Let γ be the unique scalar minimizer and c=I₄(γ).

## A uniform one-dimensional test

For any real signed measure σ of zero mass supported on I,

    ||σ||_KR ≤ [7/(6√6)] I₄(σ)^(1/4),                                 (1)

where the left side is sup_f |∫f dσ| over 1-Lipschitz real f on I. Infinite right side is allowed. In particular ||μ−ν||_KR is W₁(μ,ν) for probabilities on I.

Subtract f(0), giving |f(x)|≤|x|. Choose a>0 and extend f continuously outside I by f(1/2) exp(−(x−1/2)/a) on the right and f(−1/2) exp((x+1/2)/a) on the left. Write F for the extension. It is integrable and in H¹, with

    ∫(|F|²+a²|F'|²) ≤ 1/12 + a² + a/2.

The first two terms bound the contributions on I. Each tail contributes exactly a times its endpoint value squared to the sum of its two integrals. By Hölder and Plancherel,

    ||F̂||_(4/3) ≤ (∫(1+(2πaξ)²)^(−2) dξ)^(1/4)
                       (∫(1+(2πaξ)²)|F̂|²)^(1/2)
                  ≤ (4a)^(−1/4) (1/12+a²+a/2)^(1/2).

Taking a=1/9 gives the displayed constant, since its square is 49/216. Fourier inversion against σ is valid: H¹ makes F̂ integrable in one dimension and F is continuous. Hölder against σ̂ now proves (1). The choice of a gives a simple exact constant and is close to the optimum of this particular extension bound; no sharpness claim is made.

## Stability at every positive limiting density

Let A_j⊂[1,N_j] be integer B3 sets, N_j→∞, m_j³/N_j→λ∈(0,∞), and μ a subsequential weak limit of the centered spatial probability measures. Define d=∫x dμ, v=∫x²dμ, v*=∫x²dγ, D=W₁(μ,γ), and K=46656/2401. Then for every 0≤a≤2,

    λ [ c + a(3d²/2+45(v−v*)²/8) + ((2−a)/(6−a)) K D⁴ ] ≤ 2.         (2)

The q=1 remainder inequality for the actual measures is (1) of RESEARCH_MODULAR_SPATIAL_MOMENTS.md. Finite smoothing and Fourier Fatou give I₄(μ)≤2/λ. Its quadratic remainder has the displayed first and second moment lower bounds. Its quartic remainder is I₄(μ−γ)≥K D⁴ by the uniform Lipschitz test above. In particular if ε=2/λ−c, then D⁴≤(2401/15552)ε. This quantifies the proximity of the *entire spatial distribution* to the fixed minimizer, even for profiles that share their first several moments with it.

Suppose in addition that even and odd residue masses each tend to 1/2. Along a common subsequence let η₀,η₁ be the two conditional spatial probability laws, so μ=(η₀+η₁)/2. Define Dₚ=W₁(η₀,η₁) and dₛ=∫x d[(η₀−η₁)/2]. The finite q=2 inequality gives the stronger

    λ [ c + a(3d²/2+45(v−v*)²/8) + ((2−a)/(6−a)) K D⁴
          + max((45/2)dₛ⁴, (2916/2401)Dₚ⁴) ] ≤ 2.                    (3)

Indeed the two Fourier components contribute the sum I₄(μ)+I₄(σ) after multiplying joint energy by q=2, with σ=(η₀−η₁)/2 of zero mass. Its degree-two convolution moment gives the first term in the maximum, as in the spatial-moments note. Formula (1) gives I₄(σ)≥K Dₚ⁴/16. This retains the parity penalty even if the two conditional populations have exactly the same mean and variance. For example their average absolute cumulative-distribution discrepancy on the unit interval equals Dₚ by the one-dimensional W₁ formula. This supplies an observable in the original integer arrays.

These estimates apply away from saturation as well as at the scalar threshold. They leave profiles having μ=η₀=η₁=γ admissible in this relaxation. No leading improvement valid for all B3 arrays, nor the coefficient-one root theorem, follows from them alone.
