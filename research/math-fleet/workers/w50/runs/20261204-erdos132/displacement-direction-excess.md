# Direction counts and linear rare-distance bounds

For an n-point planar set A, let J count its distinct positive distances, let R count the distances with at most n unordered realizations, and let t(d) be the number of distinct unoriented displacement directions at length d. For fixed k define E_k(A) = Σ_d max(t(d)−k,0). For k=2 or 3, every sequence of such sets with n→∞ satisfies

    R + E_k(A)/k ≥ (2/k − 1/2)n − o(n).

In particular, when the total excess above two directions per length is o(n), R≥n/2−o(n). The analogous threshold of three directions gives R≥n/6−o(n). These statements quantify how many rare lengths or extra displacement directions an arbitrary configuration must contain. They include all planar configurations admitting a nonsimilarity invertible affine map that preserves their equal-distance relations: a direction vector v of fixed length d must then satisfy both |v|²=d² and vᵀMv=d′², where M is the positive definite nonscalar pullback of the Euclidean quadratic form. Diagonalize M in orthonormal coordinates. These two independent equations in v₁²,v₂² determine both squares uniquely, giving at most four signed vectors or two unoriented directions.

**Proof.** Every nonzero element of A−A has a unique length d, and the two vectors of each unoriented direction at d differ by sign. Hence

    |A−A| = 1 + 2 Σ_d t(d) ≤ 1 + 2kJ + 2E_k(A).

The number J−R of frequent lengths is at most n(n−1)/(2(n+1)) < n/2. For any fixed integer s≥2 and 2n≥4s²−6s+3, Grynkiewicz and Serra, Theorem 1.1(a), applied to A and −A, yields the dichotomy

    A is covered by fewer than s parallel lines, or
    |A−A| ≥ (4−2/s)n−2s+1.

The minimum joint cover parameter for A and −A agrees with the minimum number of parallel lines covering A, because reflection through zero preserves parallelism.

In the large-difference case, these inequalities imply

    R + E_k(A)/k ≥ (2/k − 1/2 − 1/(k s))n − s/k.

In the other case A has a line supporting at least n/(s−1) sites. The W50 positive-density-line estimate in line-gap-count.md gives R≥n/2−O_s(n^(2/3)). This suffices for both values of k. For each fixed s take the lower limit as n→∞, and then let s tend to infinity, to give the claimed uniform asymptotic statement. The additive input is [Grynkiewicz and Serra, Properties of two dimensional sets with small sumset](https://arxiv.org/abs/0710.3127).

General configurations can have quadratically many distinct displacement directions counted with their lengths. The bound controls families with few extra directions; it leaves the unrestricted rare-distance question open.
