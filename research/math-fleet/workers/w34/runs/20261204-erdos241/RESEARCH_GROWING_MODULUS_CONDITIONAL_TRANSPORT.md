# Single-label spatial distributions across growing residue moduli

Worker w34, 2026-12-05 UTC. This is a written interval theorem from the product energy and transport inequalities. It concerns one label drawn from A, with its original residue retained.

Let f_r be nonnegative measures on I=[−1/2,1/2], indexed by G=Z/q, with masses ρ_r summing to one. Denote the uniform probability on G by u_q. Let γ minimize the real-line autoconvolution energy among probability measures on I and c=∫|γ̂|⁴. For ρ_r>0 write η_r=f_r/ρ_r and define

    D = Σ_{r:ρ_r>0} ρ_r W₁(η_r,γ),       V = Σ_r |ρ_r−1/q|.

Write E(f)=Σ_s ||Σ_{r+t=s}f_r*f_t||²₂, K=46656/2401 and ε=qE(f)−c. Then

    c V⁴ + (K/3) D⁴ ≤ q ε.                                             (1)

For q>1 the first coefficient can be strengthened to cq/(q−1). The bound concerns the complete conditional spatial distributions averaged with their actual masses, and includes empty residue classes in the residue error V.

## Proof

Set e_r=f_r−ρ_rγ. Each e_r has zero mass and its Kantorovich–Rubinstein norm equals ρ_r W₁(η_r,γ) when ρ_r>0, with norm zero otherwise. Counting-measure convolution on G gives E₄(ρ)=Σ_s(ρ*ρ)(s)². Equation (1) of RESEARCH_MODULAR_SPATIAL_MOMENTS.md with its parameter zero yields

    ε ≥ c[qE₄(ρ)−1] + qE(e)/3.                                         (2)

For the first term, use unnormalized finite Fourier coefficients. Cauchy–Schwarz and finite Plancherel give

    V² ≤ q Σ_r |ρ_r−1/q|² = Σ_{χ≠0}|ρ̂(χ)|².
    V⁴ ≤ (q−1)Σ_{χ≠0}|ρ̂(χ)|⁴ = (q−1)[qE₄(ρ)−1].

For the second term, put s=1/9 and w(ξ)=1+(2πsξ)². Every real 1-Lipschitz test on I may be anchored at zero and exponentially extended as in RESEARCH_SPATIAL_TRANSPORT_STABILITY.md. Its extension F satisfies ∫ w|F̂|² ≤ B²=1/12+s²+s/2. Cauchy–Schwarz in Fourier inversion then gives

    ||e_r||_KR ≤ B (∫ |ê_r(ξ)|²/w(ξ) dξ)^(1/2).

This Hilbert space estimate allows different optimizing test functions in every residue. Let Eχ(ξ)=Σ_r χ(r) ê_r(ξ). Applying Cauchy–Schwarz to the sum over r, then Plancherel on G, yields

    D ≤ B [Σ_χ ∫ |Eχ(ξ)|² / w(ξ) dξ]^(1/2).

One further Cauchy–Schwarz over all (χ,ξ) gives

    D ≤ B [q/(4s)]^(1/4) [qE(e)]^(1/4).

Here ∫ w⁻²=1/(4s) and Σ_χ∫|Eχ|⁴=qE(e). With s=1/9, B/(4s)^(1/4)=7/(6√6)=K^(−1/4), so (K/q)D⁴≤qE(e). Combining the two contributions in (2) proves (1), including q=1 where V=0. Infinite energy makes the assertion immediate.

## Finite B3 arrays and the range of q

Let A⊂[1,N] be B3, m=|A|≥2, N≥2 and λ=m³/N. For H a positive multiple of q smooth the real coordinate of each label by independent U∼Unif[0,H], keep its original residue, center at (N+1+H)/2 and divide by L=N−1+H. Give each label total mass 1/m. The f_r above are the resulting component laws. The cube-rate bound in RESEARCH_MODULAR_CUBE_RATE.md gives the explicit input

    ε ≤ [2L/(λN)] [sqrt(1+v²)+v]²−c,
    v=(m−1) sqrt(q/(3mH)).

For δ=qm/N≤1 choose H=q ceil(Nδ^(1/3)/q). Then

    ε ≤ (2/λ−c) + [213/(16λ)] δ^(1/3).                                 (3)

For each nonempty residue let η_r⁰ denote its ORIGINAL conditional law with centered coordinate (a−(N+1)/2)/(N−1). In the indicated smoothing coupling the coordinate moves by at most H/L: the change of scale and the centered box noise each cost at most H/(2L). Therefore the original average D₀ satisfies D₀≤D+H/L. The count error V is unchanged by smoothing. These statements are finite and require no regularity of the label distribution.

In particular consider N_j→∞, λ_j→2/c and arbitrary moduli q_j≥1. If

    q_j (2/λ_j−c)_+ → 0      and      q_j⁴ m_j/N_j → 0,                (4)

then V_j→0 and D₀,j→0. The second condition makes q_j δ_j^(1/3)→0 and H_j/L_j→0. In the cubic-density regime N_j comparable to m_j³ it is equivalent to q_j=o(√m_j). If no convergence rate for λ_j is given, (4) still allows q_j tending to infinity sufficiently slowly. It does not assert this conclusion for every q_j=o(√m_j) without the first condition.

For any tests Φ_j(r,x) uniformly bounded by M and uniformly L₀-Lipschitz in x, with arbitrary dependence on r, the discrepancy of the original joint law from u_q times γ is at most L₀D₀+MV. This follows by first replacing each conditional law by γ at its own mass and then replacing ρ by u_q. Thus (4) gives a uniform single-label mixing statement for such tests. The earlier product estimate at q=o(N/m) instead controls the sum or difference of two independently sampled labels. No leading saving for arbitrary B3 sets follows from (1) alone.
