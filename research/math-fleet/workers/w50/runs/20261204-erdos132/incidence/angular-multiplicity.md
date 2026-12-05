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

## Polynomial-diameter integer lattice configurations

Suppose A is a subset of the square integer lattice or of the Eisenstein integer lattice, up to a common similarity, and in these lattice units its diameter is at most n^C for a fixed C. The conclusion becomes R≥n^{1−o(1)}. In particular it applies to every arrangement of n occupied sites in such a polynomial-sized lattice region.

Indeed, a nonzero squared length s is an integer between 1 and n^{2C}. The Gaussian and Eisenstein integer rings are Euclidean domains for their respective norms. The number of elements of norm s is at most 4τ(s) and 6τ(s), respectively, where τ(s) is the integer divisor function. To see the bound, write s as a product of rational prime powers. For a split rational prime with exponent a, the two conjugate prime factors can be assigned exponents i and a−i in at most a+1 ways. At an inert rational prime, only an even exponent can occur in a norm and it determines the exponent uniquely. A ramified rational prime also gives at most one choice. Multiplication by one of the four or six units accounts for the remaining factor. In the Gaussian case this also follows from Jacobi's two-square formula. Source: https://web.maths.unsw.edu.au/~mikeh/webpapers/paper68.pdf.

For every ε>0, τ(s)≤C_ε s^ε. For sufficiently large rational primes p the elementary inequality a+1≤2^a≤p^{ε a} handles every exponent a. For each of the finitely many smaller primes take the finite maximum of (a+1)/p^{ε a} over nonnegative integers a, and multiply their maxima into C_ε. The resulting upper bound B=n^{o(1)} in the finite theorem gives the stated exponent. The normalization must use one lattice unit for all sites in the configuration; a diameter bound only after an arbitrary real rescaling would not imply the divisor estimate.
