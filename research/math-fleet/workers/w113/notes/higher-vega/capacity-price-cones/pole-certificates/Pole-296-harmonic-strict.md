# A uniform physical gap on closed Vega16 pole cone 296

For every normalized capacity vector in original pole representative 296, including every boundary vector, the minimum unordered edge energy of a physical half satisfies

    β(w) ≤ 1/50 − 23882866335/20933573915604680704 ≤ 1/50 − 1/876510115.

The exact gap is approximately 1.1408881461 × 10⁻⁹. It improves the previous certified uniform gap by a factor greater than 7,082. The value reported here is a guaranteed gap. The proof supplies no weighting attaining it.

## Interpolating the original physical halves

Use the original 379 full-dimensional cells on the 5,237 generators. Their coverage and 74,409,787 primary polarized inequalities are established by the exact replays in Pole-296-pyramids.md and Pole-296-strict.md. Write a normalized generator as ρᵢ/Wᵢ. For any physical policy with multiplicities cₖ of total C and doubled feasible halves zᵢᵏ on its generators, define

    dᵢⱼ = (4 C WᵢWⱼ − 25 Σₖ cₖ (zᵢᵏ)ᵀ A zⱼᵏ)/(200 C WᵢWⱼ).

Here A counts every physical adjacency symmetrically. For barycentric coefficients λᵢ, the interpolated half of each policy k has mass 1/2 and satisfies the capacities at w. The average unordered energy of these halves equals 1/50 − Σᵢⱼλᵢλⱼdᵢⱼ. The least physical energy is bounded by the average.

The normalized generators lie in the 15-dimensional affine hyperplane of coordinate sum one. Carathéodory's theorem gives a representation using at most 16 of them, for every w in any closed cell. Choose one such representation. Write Z for the generators whose diagonal slack under the cell's original primary policy equals zero and P for the rest. Put t = Σᵢ∈P λᵢ. All original primary polarizations are nonnegative. If the positive diagonal slacks in P are d₁ ≤ ⋯ ≤ dₘ, set

    b = 1/(Σ_{j=1}^{min(16,m)} 1/dⱼ).

Weighted Cauchy–Schwarz on the chosen positive support yields Σᵢ∈P dᵢᵢλᵢ² ≥ b t². Thus the original policy offers gap b t². The 317 cells having empty Z have t=1 throughout.

## A second policy on the 62 contact cells

On any cell having nonempty Z, use the companion policy specified by its original selectors. Its catalog selectors define a genuine physical half on every generator of the cell. Let h be its smallest normalized polarization on Z × Z and a its smallest polarization on Z × P. The verifier reads the original halves, checks each mass and capacity, and computes both minima directly. Across the 62 contact cells the replay checks 212 unordered Z × Z positions and 54,446 mixed positions.

For the same policy restricted to a normalized positive-side combination, its unordered energy is at most 1/16. Indeed, consider any nonnegative mass vector of total 1/2. If two positive sites are nonadjacent, shifting their combined mass to whichever has the greater weighted neighborhood preserves total mass and weakly increases edge energy. Repetition gives a clique-supported vector. A triangle-free graph has cliques of size at most two, which gives the bound (1/2)²/4. This comparison places no capacity condition on the maximizer, so it bounds in particular every physical half used by the policy.

Set z=1/50−1/16=−17/400. The secondary gap at w is bounded below by

    h(1−t)² + 2a t(1−t) + z t².

For a rational T=k/65536 the three quadratic Bernstein coefficients of this expression on [0,T] are h, h(1−T)+aT, and h(1−T)²+2aT(1−T)+zT². If all three are at least bT², the secondary policy suffices for t≤T; for t≥T the primary policy suffices. Each stored T is verified by exact rational comparison. For the whole cone the smallest verified gap occurs in the cell with facet path [28,23,18,22].

The standalone supplementary replay is `node verify-pole-296-harmonic-strict.mjs`. Its per-cell rational bounds, physical mixed minima and certified split parameters are in pole-296-harmonic-strict-replay.json. Source controls are the original pole-296-pyramid-certificates.json and pole-296-strict-additional-halves.json. The proof uses the unchanged original nonnegativity certificate, with direct numerical checks on 189,138 primary diagonal positions.
