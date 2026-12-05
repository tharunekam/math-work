# Length multiplicity versus the number of directions per length

For an n-point planar set A and a nonzero directed translation vector v, let t(v) be the number of p∈A with p+v∈A. Then t(v)=t(−v). For a realized length d, let B(d) be the number of distinct **unoriented** directions of segments of length d. In a fixed unoriented direction, a length fixes its displacement up to sign, and the unordered multiplicity in that direction is t(v) for either choice of sign. Put B=max_d B(d), and let R denote the canonical number of distances occurring between one and n unordered pairs.

**Finite theorem.** If 1≤m<n and mB≤n, then m≤BR. Equivalently, for n≥2 one may take m=min(n−1,⌊n/B⌋) whenever this is positive. A sequence with B=o(√n) has R→∞. If B is bounded, R is at least a fixed positive fraction of n. This result uses the directional complexity of the individual lengths and makes no algebraic assumption on the coordinates.

**Proof.** Call a nonzero translation vector popular if t(v)>m. Every set of points yields only finitely many realized nonzero translation vectors.

If there is a popular vector, choose one, w, of largest Euclidean length. Among its bases P={p∈A:p+w∈A} choose p₀ minimizing w·p. There are at least m other bases. For every such p we have w·(p−p₀)≥0, whence

    |w+p−p₀|² = |w|² + 2 w·(p−p₀) + |p−p₀|² > |w|².

The endpoints p+w are distinct sites of A. Each length d=|w+p−p₀| exceeds the length of every popular vector. In each of its B(d) individual directions, d is consequently attained at most m times. Its unordered multiplicity is at most mB(d)≤mB≤n, so d is rare.

Furthermore, w·(p+w−p₀)≥|w|²>0 for each selected endpoint. Thus for a fixed d and a fixed unoriented direction at most one of the two antipodal vectors from p₀ occurs among these endpoints. Every selected rare length accounts for at most B(d)≤B of them. At least m endpoints have been counted, proving m≤BR.

If there is no popular vector, every realized length already has unordered multiplicity at most mB≤n. Take p₀ to be an extreme point of A in a generic linear projection; all n−1 other sites lie in a common open half-plane through it. Each length from p₀ occurs at no more than B endpoints. Hence n−1≤BR, which again implies the theorem.

**Consequences.** For a configuration with only finitely many allowed equal-length rotations in a group Γ of order M containing −1, one has B≤M/2. This gives an explicit linear bound, without requiring all translation vectors to come from the same lattice. For a general bounded-R sequence the theorem forces a distance with Ω(√n) different unoriented directions. One must still treat configurations of large directional complexity in the unrestricted problem.
