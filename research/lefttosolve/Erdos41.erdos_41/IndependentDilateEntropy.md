# Quantitative equidistribution under independent integer dilations

Let F be a finite B_h row of N integer sites and diameter V. Fix a nonzero real lattice step λ and let φ(k)=E exp(2πik X/λ) for a uniform site X∈F. Put B=h!(hV+|λ|+1)/N^h. Let d₁,…,d_r≥2 be multiplicatively independent integers. For any finite collection Λ of distinct frequencies k∏d_i^{j_i} of absolute value ≤|λ|/2, with one fixed nonzero integer k and arbitrary nonnegative exponent vectors, one has

    Σ_(t∈Λ) |φ(t)|^(2h) ≤ (π²/4) e² (1+log B)^r.           (1)

Assume for each i that a partial permutation of F misses a fraction δ_i and on all its edges satisfies |(d_i x−y)/λ−β_i−z|≤ε_i for some integer z. The offsets β_i can differ, and no commutation of the finite permutations is needed. For L≥1 with |k| (∏d_i)^(L−1)≤|λ|/2, put C_r=π²e²/4, a=∏d_i and d₀=min_i d_i. Then

    |φ(k)| ≤ 2(L−1) Σ_i δ_i
             + 2π |k| max_i ε_i (a^(L−1)−1)/(d₀−1)
             + [C_r (1+log B)^r/L^r]^(1/(2h)).             (2)

For r exact full matchings and fixed k, |λ| comparable with N^h, bounded V/N^h, this gives |φ(k)|=O((log N)^(−r/(2h))). For exact but partial matchings, optimizing L inside the available frequency range yields O_({d_i},h)(((Σ_iδ_i)(1+log B))^(r/(2h+r))). These are finite estimates on rows supporting the stated affine matchings. Ordinary three-sum uniqueness by itself does not imply those matchings exist.

## A prime-valuation Fourier estimate

Suppose Λ is any finite set of nonzero integers on which the map t↦(v_(p₁)(t),…,v_(p_r)(t)) is injective, for some distinct primes. Then for every s≥2 and arbitrary complex coefficients,

    ||Σ_(t∈Λ) a_t exp(2πitx)||_(L^s(T))
       ≤ (s−1)^(r/2) (Σ_t |a_t|²)^(1/2).                  (3)

The valuation decomposition is related to Chang's prime-valuation energy lemma. For a standard presentation see §9.2 of [Ben Green's additive-combinatorics notes](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf). We include the smoothness argument giving exactly the stated s dependence.

For the first prime p, split the polynomial by exact valuation j into polynomials D_j. The circle sigma-field of functions invariant under translation by 1/p^(j+1) contains all higher-valuation terms and the conditional expectation of D_j onto it is zero. This follows immediately from averaging over the finite subgroup of order p^(j+1). For a sum M measurable there, the second-order L^s smoothness inequality gives

    ||M+D_j||_s² ≤ ||M||_s²+(s−1)||D_j||_s².

Indeed define H(t)=(∫|M+tD_j|^s)^(2/s). Where the norm is nonzero the term from the second derivative of the outer power is nonpositive, and the inner second derivative is bounded by s(s−1)∫|M+tD_j|^(s−2)|D_j|². Hölder therefore gives H″(t)≤2(s−1)||D_j||_s². These bounds also hold by continuity at zeros (if the whole function vanishes there, H is a constant times a translated square). H′(0)=0 by conditional mean zero, taking the real part in the complex case. Integrating twice proves the inequality. Iterating downwards in j bounds the squared norm of the full polynomial by (s−1)Σ_j ||D_j||_s². On each valuation fiber the remaining r−1 coordinates still distinguish every frequency. Induction proves (3); at r=0 there is at most one term.

For multiplicatively independent positive integers d_i, the matrix of their prime valuations has rational column rank r, since an integral relation among the columns is precisely a multiplicative relation. Select r prime rows with nonzero determinant. Their valuations distinguish all products k∏d_i^{j_i}, including when a prime divides several of the multipliers. No pairwise coprime assumption is used.

## Application to a bounded h-sum density

As in [DissociatedDilateEntropy.md](DissociatedDilateEntropy.md), the sum of h independent X/λ, smoothed by one uniform interval of width 1/|λ| and projected to the circle, has a probability density 0≤f≤B. For s≥2 one has ||f||_(s/(s−1))≤B^(1/s). By duality in (3),

    Σ_(t∈Λ) |f̂(t)|² ≤ B^(2/s) (s−1)^r.

Take s=max(2,log B). Then B^(2/s)≤e² and s−1≤1+log B. Division by the square of the smoothing factor costs at most π²/4 up to the stated range, proving (1). The same estimate holds for any valuation-injective Λ with r coordinates.

A completed i-th permutation shows that ||φ(d_i t)|−|φ(t)||≤2δ_i+2π|t|ε_i; β_i changes only a phase. Follow any word in the multipliers using each at most L−1 times. The absolute errors from the labels along this path add to at most 2π|k|max ε_i (a^(L−1)−1)/(d₀−1), by geometric growth; the loss from omitted edges is at most 2(L−1)Σδ_i. All L^r exponent vectors in the box give distinct frequencies. At least one of their modes is bounded by the final term in (2), so comparison with the initial mode gives the claim. As in the one-dilation result, Erdős–Turán turns the simultaneous uniform modes estimate into an interval-discrepancy bound. These exponents quantify an assumption about a finite family of correspondences, independently of the unrestricted infinite problem.
