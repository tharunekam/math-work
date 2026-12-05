# Quantitative spatial moments in the modular energy bound

Worker w34, Erdős 241. This interval estimate applies to every integer B3 set. The constants below measure how the spatial profile and residue-specific first moments can reduce the known scalar upper bound. This is written mathematics. The coefficient-one asymptotic remains open.

## A stability inequality with two remainders

Use the centered interval I=[-1/2,1/2], Lebesgue measure and Fourier transform with phase exp(-2πiξx). Let γ minimize the squared L² norm of the autoconvolution of a probability measure on I. Denote this minimum by c and let v*=∫x²dγ(x). Existence follows from compactness and Fourier Fatou. Strict convexity of ∫|γ̂|⁴ and Fourier uniqueness give uniqueness, so reflection fixes γ and ∫x dγ=0.

For a finite cyclic group G of order q let f_r be nonnegative measures supported on I. Their masses ρ_r sum to one. Set e_r=f_r−ρ_rγ. Write convolution over G and the line together, with counting measure on G. Define E(f)=Σ_s ||Σ_{r+t=s}f_r*f_t||₂², E₄(ρ)=Σ_s(ρ*ρ)(s)² and g_s=Σ_{r+t=s}ρ_r γ*e_t. If E(f) is infinite the inequalities are automatic. Otherwise the nonnegative measures f_r*f_r have L² densities by domination, and all subsequent Fourier products are integrable by Hölder.

For every 0≤a≤2,

    E(f) ≥ c E₄(ρ) + a Σ_s ||g_s||₂² + ((2−a)/(6−a)) E(e).          (1)

To see this, put z=ρ̂(χ)γ̂(ξ) and w=Σ_r χ(r) ê_r(ξ). Finite-group Plancherel uses the average q⁻¹Σχ. The scalar fourth-power remainder is

    |z+w|⁴−|z|⁴−4|z|² Re(conj(z)w)
      = 2|z|²|w|² + (2 Re(conj(z)w)+|w|²)².

After subtracting a|z|²|w|², divide by |w|⁴ when w≠0. The result is at least (2−a)t²+(2t+1)² with t=Re(conj(z)w)/|w|², whose minimum is (2−a)/(6−a). The w=0 case is exact. The integrated derivative is nonnegative. Indeed its coefficient against the r-th directional scalar derivative is (ρ*ρ*ρ̃)(r)≥0, and minimality of γ gives Re∫|γ̂|²γ̂ conjugate(f̂_r) ≥ ρ_r c. This follows by taking the one-sided derivative along the probability segment to f_r/ρ_r when ρ_r>0, with the zero-mass case immediate. The integral of |z|²|w|² is Σ||g_s||², and that of |w|⁴ is E(e). This proves (1). Its derivation also retains **full coefficient one** on |w|⁴ at any χ where ρ̂(χ)=0, in place of the smaller common coefficient.

Write d_r=∫x df_r and b_r=∫x²df_r−ρ_r v*. The functions g_s on [-1,1] have zero integral, first moment (ρ*d)(s) and second moment (ρ*b)(s). The components of e*e also have zero integral; their second moments are 2(d*d)(s). These follow by expanding (x+y) and (x+y)² and using ∫e_r=0 and ∫x dγ=0. The orthogonal tests t and t²−1/3 on [-1,1] have squared norms 2/3 and 8/45. Applying Bessel's inequality to (1) gives the explicit bound

    E(f) ≥ c E₄(ρ)
      + a[(3/2)||ρ*d||₂² + (45/8)||ρ*b||₂²]
      + (45/2)((2−a)/(6−a))||d*d||₂².                                (2)

Both f and e may be measures; all functions to which Bessel is applied are the L² convolution densities just established. Norms of residue vectors in (2) are unnormalized.

## An unconditional finite interval form

Let A⊂[1,N] be B3 with m≥1, let H be a positive multiple of q, and put L=N−1+H. Smooth every label with the uniform distribution on [0,H], subtract (N+1+H)/2, and divide coordinates by L. Give each label mass 1/m and retain its original residue. Then the f_r are supported on I and their quantities in (2) are exactly

    ρ_r = #(A in class r)/m,
    d_r = (1/m) Σ_{u∈A, u≡r} (u−(N+1)/2)/L,
    b_r = (1/m) Σ_{u∈A, u≡r} [(u−(N+1)/2)²+H²/12]/L² − ρ_r v*.

Write R_a for the right-hand side of (2). The exact signed B3 fiber estimate and box smoothing proved in RESEARCH_MODULAR_CUBE_RATE.md imply

    (q m³/N) R_a ≤ (2L/N)[sqrt(1+v²)+v]²,
    v=(m−1)sqrt(q/(3mH)).                                             (3)

Indeed the unnormalized, unscaled energy in that proof is at most (2m/q)[sqrt(1+v²)+v]². Dividing measures by m contributes m⁻⁴, and scaling space to unit length multiplies squared energy by L. For m≥2, δ=qm/N≤1 and H=q ceil(Nδ^(1/3)/q), the right side of (3) is bounded by 2+(213/16)δ^(1/3), by the same elementary estimate. Thus the new moment terms and the usual modular energy term share a single budget with a controlled finite error.

## Centering and opposite parity biases

In the remainder take sequences with N→∞ and m³/N→λ in (0,∞), and pass to weak spatial limits on I. For q=1 the resulting probability μ obeys

    λ [c + 3 d² + (45/4)(v−v*)²] ≤ 2,                                (4)

where d=∫x dμ and v=∫x²dμ in centered coordinates. Equation (4) uses a=2 and H/N→0. All moments here are about the fixed midpoint, including v. Thus at a prescribed centroid displacement the admissible density drops explicitly. The argument also controls any fixed polynomial moment: if P_j is the j-th Legendre polynomial on [-1,1], replace the two displayed terms by the sum of (2j+1)|∫P_j d[γ*(μ−γ)]|² over j≥1. The complete sum is 2||γ*(μ−γ)||₂² by orthogonal completeness. Each integral is triangular in the ordinary moments of μ−γ with an explicit nonzero leading coefficient.

For q=2, suppose the limiting two residue masses are 1/2 each. Write d_χ=∫x d(f_0−f_1) for the limiting unnormalized contrast, and d,v for the moments of their total probability. Separate the principal and sign character before applying Bessel. The principal energy obeys (4)'s lower bound, and the sign has zero mass, so its autoconvolution has second moment 2 d_χ². Hence

    λ [c + 3 d² + (45/4)(v−v*)² + (45/2)d_χ⁴] ≤ 2.                   (5)

This conclusion also holds for sequences whose original parity masses merely tend to 1/2. The rescaled f_r converge weakly on the compact interval along a subsequence, and Fourier Fatou makes E lower semicontinuous. Inequality (3)'s upper bound applies to their actual energies before passage to the limit. The same argument works for any fixed q by retaining the full quartic contribution at every zero of the limiting mass transform. For example when ρ is exactly uniform, qE(f) is at least the principal moment bound plus (45/2)Σ_{χ≠0}|Σ_rχ(r)d_r|⁴. This measures the coupling of label position and residue even when the residue counts alone are perfectly uniform.

At scalar saturation (4) and (5) give exact centroid, second-moment and parity-contrast constraints. They also quantify these restrictions at lower densities. Symmetric profiles with residue-independent placements satisfy the displayed moment conditions, so additional information is required for the original interval conjecture. The scalar variational bound is due to White, https://doi.org/10.4153/S0008439523000565 . The tensorization and finite box estimates used here are proved in the worker's RESEARCH_MODULAR_ENERGY.md and RESEARCH_MODULAR_CUBE_RATE.md.
