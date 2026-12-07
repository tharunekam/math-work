# Hilbert–Schmidt bounds for the geometric Salem profiles

Let μ be a finite compact measure with |widehat μ(ξ)|≤C(1+|ξ|)^(−1/3). Write A f=widehat(fμ) on L²(μ). For every nonnegative w∈L^(3/2)(R) the positive form f↦∫w|Af|² is a Hilbert–Schmidt operator P_w and

    ||P_w||_(S₂) ≤ C' ||w||_(3/2).

First let w be bounded with compact support. The operator T=√w A is Hilbert–Schmidt since μ is finite and w integrable. The squared Hilbert–Schmidt norm of T*T equals that of TT*, giving the exact formula

    tr(P_w²)=∬ w(ξ) w(η) |widehat μ(ξ−η)|² dξ dη.

The double integral is bounded by C²||w||_(3/2)² times the one-dimensional Hardy–Littlewood–Sobolev constant with kernel |ξ−η|^(−2/3), since 2/(3/2)+2/3=2. The inequality is stated at the start of [Lieb, Annals of Mathematics 118 (1983), 349–374](https://doi.org/10.2307/2007032). Truncate w from below by an increasing sequence of bounded compactly supported weights. The same inequality for the positive tails gives Cauchy convergence in S₂ and monotone convergence identifies the limit with the form.

For any orthonormal f_1,...,f_m the density K=Σ_i |Af_i|² obeys ∫K³≤(C')³m^(3/2). Indeed ∫wK is the trace pairing of P_w against their rank-m projection of Hilbert–Schmidt norm √m. Dualize over the nonnegative unit ball of L^(3/2). In fact the same argument bounds the L³ norm of Σ_i λ_i |Af_i|² by C'||λ||₂ for any nonnegative finitely supported λ. The mixed principal sixth compression from [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md) takes w=|Ag|²|Ah|². Every g,h∈L²(μ) has Ag,Ah∈L⁶ by the first inequality with arbitrary w and duality, so these weights are covered. This direct stress test checks every w and does not presume a genuine B₃ row.

## The compact origin profiles have the required Fourier decay

Use r_j=L^j, j≤0, and μ=Σ_j r_j^(1/3) (D_(r_j))_*ν from [CriticalSignedConvolutionModel.md](CriticalSignedConvolutionModel.md). The shell has decay exponent γ=17/48>1/3. For |ξ|≥1 the shells with r_j≤|ξ|⁻¹ have total mass O(|ξ|^(−1/3)). For the remaining shells the geometric series Σ r_j^(1/3−γ)|ξ|^(−γ) has the same bound.

For the dimension-2/3 model from [CriticalSignedEndpointModel.md](CriticalSignedEndpointModel.md) the shell decay is (1+|ξ|)^(−1/3)(1+log(1+|ξ|))^(−B) with B=(A−1)/2>1. Large shells contribute O(|ξ|^(−1/3)Σ_(k≥0)(1+k)^(−B)), again sufficient. The assertions apply to any complete finite or infinite segment of these origin shells, with constants uniform after normalizing a whole compact segment by dilation in the model's usual way.

A physical upper cutoff may cut the largest included shell partway. For a fixed compact normalized shell, restriction to any half-line has Fourier bound O((1+|ξ|)^(−γ) log(2+|ξ|)) in the first model. In the endpoint case it retains the bound (1+|ξ|)^(−1/3)(1+log(1+|ξ|))^(1−B). To verify, place the shell in the interior of one periodic interval and smooth its interval cutoff by a bounded approximate identity; the coefficients are bounded uniformly by C/(1+|k|). Split the convolution sum with the decaying shell coefficients at |k|=|ξ|/2 and |k−ξ|=|ξ|/2. The region near zero costs at most one logarithm, the region near ξ is bounded by C|ξ|⁻¹ times the partial sum of the original decay weight, and the joint tail by summation of k^(−1−γ) with its logarithmic factor. Uniformity for real ξ follows by writing ξ=k+θ, |θ|≤1/2, using the real Fourier estimate for the shell or absorbing this bounded modulation into the same compact periodic shell. Pass to the sharp cutoff by atomlessness. In the first model choose any exponent strictly between 1/3 and γ after the logarithmic loss. In the endpoint model take A>5 so that B−1>1, enough even if the same estimate is summed across all remaining annuli. The ordinary and signed convolution capacities persist under restriction by positivity.

Consequently the principal part of the full Hilbert–Schmidt compression test is satisfied by these critical geometric profiles. This statement concerns the deterministic physical profile and the associated extension operator. Constructing an equivariant law for the full nonlinear field with that profile remains a separate problem.

