# Additively structured distance spectra at three pins

Let P be n distinct planar sites, let D_p={|x−p|:x∈P,x≠p}, and let R(P) count realized positive distances that occur on at most n unordered pairs. Suppose three noncollinear sites p₀,p₁,p₂ have the following property. For each pin, either its ordinary spectrum D_p or its squared spectrum {d²:d∈D_p} is covered by n^o(1) complex generalized arithmetic progressions of rank at most r, with each coordinate interval of length at most n^C. Here r,C are fixed, the three choices of ordinary or squared spectra may differ, and all generators and translations may vary with n. Then

    R(P) ≥ n^(1−o(1)).

The progressions can be nonproper and have unrelated generators. In particular the conclusion holds when the relevant three spectra individually satisfy |B+B|≤K|B| for fixed K. It also holds when the full ordinary or squared distance set has that bounded-doubling property.

## Coordinates from three pins

Use p₀ as origin, let v=p₁−p₀ and w=p₂−p₀, and let H be their positive-definite real Gram matrix. For x∈P put s_i=|x−p_i|². If x−p₀=c₁v+c₂w then

    (c₁,c₂)ᵀ = ½ H⁻¹ (s₀+|v|²−s₁, s₀+|w|²−s₂)ᵀ.

In particular, identifying the plane with ℂ, x is an affine-linear function of the three real scalars s₀,s₁,s₂. Its three coefficients in ℂ depend only on the pins. The pins may be arbitrarily close to collinear; the argument requires only invertibility of H, not a bound on H⁻¹.

An ordinary spectrum covered by progressions has its squared spectrum covered by the same number of possibly larger-rank progressions. For one progression write its elements as g₀+∑k_j g_j with integer k_j in intervals beginning at 0 (shift g₀ to arrange this). Its squares lie in a progression with translation g₀² and generators 2g₀g_j, g_j², and 2g_jg_l for j<l. The associated coefficients k_j, k_j² and k_jk_l are integers of magnitude at most n^O(C). Dropping their dependence only enlarges the containing progression. Thus rank remains bounded in terms of r. For a pin x=p_i the vanishing squared distance must also be allowed: adjoin the singleton progression {0} to each squared-spectrum cover.

Let t_i be the resulting cover sizes. For any one triple of covering progressions, the displayed affine map has its image in another complex progression with rank bounded by the sum of their ranks and with polynomially bounded side lengths. This follows by multiplying each generator by its corresponding coefficient and listing the generators of all three progressions together. Taking the at most t₀t₁t₂=n^o(1) triples covers P. The Chang factorization bound and diameter peeling for unions of complex progressions now give R(P)≥n^(1−o(1)). For bounded doubling, the Green–Ruzsa structure theorem in the torsion-free additive group of ℝ puts each relevant spectrum in one proper progression of K-bounded rank and size O_K(|B|); here |B|≤n². A full-spectrum progression covers each pinned spectrum directly, with no bounded-doubling hypothesis on its subsets.

If P itself is collinear, every fixed positive distance has degree at most two at each site, and hence at most n edges. The distances from an endpoint to all other sites are pairwise distinct, so R(P)≥n−1 without assumptions about pinned spectra.

## Consequence for a hypothetical bounded-R family

Fix K. If R(P) stays bounded along n→∞, then eventually all pins whose ordinary or squared spectra have additive doubling at most K lie on a single line. Three noncollinear such pins would contradict the uniform near-full-exponent bound above. The positive-density-line result in SHARP-LINE.md then implies that the number of these pins is o(n): a line carrying at least αn sites for fixed α>0 would force R(P)≥n/2−O_α(n^(2/3)) on that subsequence.

The factorization, peeling and Freiman inputs are detailed in BOUNDED-DOUBLING-PEELING.md. The underlying theorems are [Chang, Proposition 3 and Remark 1](https://doi.org/10.1007/s00039-003-0428-5) and [Green–Ruzsa, Theorem 1.1](https://doi.org/10.1112/jlms/jdl021). This criterion is an ordinary mathematical implication and does not settle the unrestricted formal statement.
