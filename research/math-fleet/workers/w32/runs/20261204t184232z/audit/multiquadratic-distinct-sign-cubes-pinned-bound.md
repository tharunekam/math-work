# Sparse multiquadratic sign cubes with different coefficients

Let d₁,…,d_s be positive rationals with independent classes in ℚ×/(ℚ×)². Fix nonzero Gaussian rational vectors uᵢ,vᵢ∈ℚ(i), and complex centers a₀,b₀ with a₀−b₀∈ℚ(i). Let A,B be arbitrary nonempty finite subsets of the respective sign cubes

A ⊆ {a₀ + Σ εᵢ uᵢ√dᵢ : εᵢ∈{−1,1}},
B ⊆ {b₀ + Σ σᵢ vᵢ√dᵢ : σᵢ∈{−1,1}}.

Suppose uₕ≠vₕ and uₕ≠−vₕ for at least one index h. Every circle centered at any point of A contains at most four points of B. The same bound holds with the colors exchanged. In particular, for the actual set of Euclidean cross distances D,

4 |D| ≥ max(|A|, |B|).

This holds for all sizes, without any density, independence of the selected signs, or disjointness assumption on the two masks. The common-center, matching-coefficient case for disjoint balanced sign masks has the stronger inequality 2|D|≥|A| in the companion proof (blob e0f852c71f186949de4fdcaf116b1eeee7191cbb). Matching up to independent signs of the vᵢ describes the same cube.

## Proof

Fix a pin a∈A with sign tuple ε, a squared distance λ, and one of the two possible signs σₕ of an opposite point. For any candidate sign tuple σ put g=a₀−b₀ and wⱼ=εⱼuⱼ−σⱼvⱼ. Write ⟨x,y⟩=Re(x conjugate(y)). The squared distance equals

|g|² + Σⱼ dⱼ|wⱼ|² + 2Σⱼ⟨g,wⱼ⟩√dⱼ + 2Σ_{i<j}⟨wᵢ,wⱼ⟩√(dᵢdⱼ).

All displayed coefficients are rational. The monomials ∏_{i∈J}√dᵢ form a rational basis, by independence of square classes. For completeness, adjoining the roots in order gives independent sign changes at every stage. If a previous field contained a square root of the next dᵢ, that root would be a simultaneous eigenvector for the existing sign changes. The previous basis monomials carry all distinct sign characters, so the root would be a rational multiple of a single monomial, contrary to square-class independence. This proves the basis assertion inductively.

Thus each coefficient of √(dₕdⱼ), j≠h, is fixed by λ. With σₕ fixed, wₕ is fixed and nonzero by hypothesis. That coefficient is

2⟨wₕ,εⱼuⱼ⟩ − 2σⱼ⟨wₕ,vⱼ⟩.

It determines σⱼ whenever ⟨wₕ,vⱼ⟩≠0. The vectors vⱼ for every remaining undetermined sign lie on the same real line wₕ⊥. The candidate physical points b therefore belong to a single affine line (or a single point). Its intersection with the circle |a−b|²=λ contains at most two points. There are two choices of σₕ, giving at most four. The mismatch condition is symmetric, so a pin of B has the same bound. Counting opposite points at one pin of each color proves the claimed inequality.

## Nonzero rational separation of centers

If g=a₀−b₀ is a nonzero Gaussian rational, every circle centered at either color contains at most two opposite points, with no mismatch hypothesis on uᵢ,vᵢ. Indeed the linear √dⱼ coefficient 2⟨g,εⱼuⱼ−σⱼvⱼ⟩ fixes σⱼ for every vⱼ not perpendicular to g. All remaining points lie on one affine line. This also holds for finite rational scalar alphabets along the coordinate lines.

## Finite alphabets on coordinate lines

The same argument works for B-coordinates tⱼvⱼ with tⱼ ranging in any finite set Fⱼ⊂ℚ, and a fixed pin a=a₀+Σ u'ⱼ√dⱼ with u'ⱼ∈ℚ(i). If u'ₕ differs from every t vₕ for t∈Fₕ, each pinned squared value occurs at most 2|Fₕ| times. Condition on tₕ. The mixed coefficient determines every tⱼ whose line is not perpendicular to u'ₕ−tₕvₕ; all other variations again stay on one physical line. The argument applies to an arbitrary subset of the coordinate product. This is an ordinary finite theorem about specified configurations.