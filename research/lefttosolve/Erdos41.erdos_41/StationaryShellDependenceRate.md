# A quantitative lower bound on dependence between a coarse shell and the fine tail

Use the hypotheses of [StationaryRatioProjectionDependence.md](StationaryRatioProjectionDependence.md): an integer B₃ set with positive lower cubic density, and any flow-invariant law Π of its tangents. Fix a nondegenerate compact interval J⊂(0,∞). Let P_n be the joint law of (μ|(0,2^(−n)), μ|J), and Q_n the product of its two marginal laws. Define β_n=‖P_n−Q_n‖_TV, with total variation normalized as the supremum over events. Then

    ∑_(n≥1) 2^(−n)/β_n < ∞.

In particular β_n cannot be O(n·2^(−n)), or O(2^(−n)). The same summability holds with β_n replaced by the mutual information D_KL(P_n || Q_n), using the convention that division by infinity gives zero. The reverse relative entropy D_KL(Q_n || P_n) is infinite. The statement concerns actual measures observed on the indicated shells, rather than a fixed finite discretization of their masses.

## A uniform positive-probability set of independent pairs

Take independent α,ν∼Π. Choose a fixed compact interval K_0=[a,b]⊂(0,∞) of positive length. Its expected α-mass is positive. For positive-probability α, the restriction α_0=α|K_0 has mass bounded below by some m>0 and finite 2/3-energy bounded above by M. The parameters can be chosen deterministic by countable exhaustion.

For the outer measure let λ=ν|J and truncate it to B={y∈J: ∫|y−v|^(−2/3)dλ(v)≤M}. By finiteness of its critical energy for almost every ν, the sets B exhaust λ-almost every point as M increases. The expected mass in J is positive. Hence, decreasing m and increasing M if necessary, for a positive-probability set of ν the measure λ_0=λ|B has mass ≥m. It has a uniform 2/3-Frostman ball bound, obtained by centering an enlarged ball at a point of B, and uniformly bounded 2/3-energy since its potential is at most M at λ_0-almost every point. All compact shell masses are bounded uniformly over K. These selections can be made measurably using the truncated potential kernels. By independence the set H of pairs satisfying both requirements has probability δ>0.

For every pair in H the positive-variable ratio (z−y)/x under α_0(dx)λ_0(dy)λ_0(dz) has a Lebesgue density g with **uniformly bounded L² norm**. Use the endpoint projection argument of StationaryRatioProjectionDependence with η the projective image of α_0⊗λ_0. Its 4/3-energy is uniformly bounded by the two separate 2/3-energies. The direction measure λ_0 now has a uniform Frostman bound on the entire chosen restriction, so the averaged squared L² norms of the pinned densities are uniformly bounded. Cauchy–Schwarz in the finite outer measure gives the bound for the L² norm of the mixture g. Keep only the positive half-axis in the following expressions.

There are constants c>0 and r_0>0, independent of the pair in H, for which

    F(r):=∫_(0,r) g(s)ds ≥ c r        (0<r≤r_0).

Indeed, partition J into O(1/r) intervals of length less than a r. Their squared λ_0-masses sum to at least c' r by Cauchy–Schwarz. The diagonal has zero mass, so half of the close pairs have 0<z−y<a r. For every x∈K_0 these pairs have 0<(z−y)/x<r. Integrate the lower α_0 mass bound.

## Disjoint quantiles

Set r_n=2^(−n)/b and disregard the finitely many initial n with r_n>r_0. Let Ω be the set of positive Lebesgue density points where g has a positive finite value (a representative can be defined using limits of symmetric interval averages of the ratio measure). Write L_n=|Ω∩(0,r_n)|. The mass of the part of Ω where c r_(n+1)<F(s)≤c r_n is exactly c r_n/2, by continuity of the cumulative F. Up to g-null portions of a level set this part lies below r_n because F(r_n)≥c r_n. These quantile strips are pairwise disjoint. Applying Cauchy–Schwarz to each one gives the uniform estimate

    ∑_n r_n²/L_n ≤ 4‖g‖²_2/c².

This step uses disjoint mass intervals rather than repeatedly estimating the energy of an overlapping collection of neighborhoods of zero.

For every s∈Ω the critical potential ∫|s−v|^(−1)g(v)dv is infinite, by the positive linear lower bound for the mass near a positive Lebesgue point. Since x≤b on K_0, the quantity ∫|s x+y−z|^(−1)dα_0(x)dλ_0(y)dλ_0(z) is also infinite. If s<r_n, all horizontal locations of sα_0's spatial dilation lie in (0,2^(−n)). Thus define the actual event

    E_n={ (ξ,η): ∫|x+y−z|^(−1)dξ(x)dη(y)dη(z)=∞ }.

For the samples S_(1/s)α and ν on those two observation windows, E_n holds at all s∈Ω∩(0,r_n); the normalization of the measure is a constant that does not affect infinitude. The probability of this event for independent samples is q_n=Q_n(E_n). Continuous-flow invariance makes it the same for each fixed s>0. Integrating s uniformly over (0,r_n) yields

    q_n ≥ δ E[L_n | H]/r_n.

Measurability follows either from the symmetric-average definition of Ω or from the measurable critical-energy event that contains it. Taking reciprocals, using Jensen's inequality conditionally on H, and summing therefore gives

    ∑_n r_n/q_n ≤ δ^(−1) E[∑_n r_n²/L_n | H] < ∞.

For the actual same-realization law, the earlier stationary critical cross-energy gives P_n(E_n)=0, since the two outer variables lie in J away from zero and the fine variable is bounded. It follows that β_n≥q_n. The simpler positive-probability argument also handles every initial n, or use monotonicity under enlarging the fine observation window. Substitution of r_n=2^(−n)/b proves the claimed summability.

Finally data processing for the binary observation 1_(E_n) gives D_KL(P_n || Q_n)≥−log(1−q_n)≥q_n. The strict reverse absolute-continuity failure gives D_KL(Q_n || P_n)=∞. These are necessary quantitative constraints on counterexample tangent laws. They do not eliminate the possibility of shell dependence persisting at slower rates, and the unrestricted Erdős 41 statement remains open. The analytic theorem is not formalized in Lean.
