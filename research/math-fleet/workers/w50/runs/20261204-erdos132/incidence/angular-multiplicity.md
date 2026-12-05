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

## Exceptional lengths and other imaginary quadratic lattices

Let T be a set of t exceptional lengths, let B bound B(d) for d outside T, and let h be the largest number of sites lying on one circle centered at a site of A. The same proof gives **m≤BR+th** whenever 1≤m<n and mB≤n. The selected m endpoints still occupy one open half-plane at their pin. At most th of them can represent an exceptional length, since each of those t lengths puts its endpoints on one circle about the pin. Every remaining endpoint is counted by an ordinary rare length with at most B selected representatives.

If B and t are fixed along a growing sequence, this yields liminf R/n≥min(1/B²,1/2). Indeed, on any subsequence where h/n→0 use m=min(n−1,⌊n/B⌋) in the displayed finite inequality. On a subsequence with h≥αn for some fixed α>0, the dense-circle theorem in positive-circle-sharp.md gives liminf R/n≥1/2. Passing to a subsequence on which h/n has a limit justifies this dichotomy. The dense-circle argument and its external additive-combinatorics ingredients are conventional mathematics; the bounded-directions finite statement itself has been submitted to the pinned Lean checker.

The near-linear lattice result also holds uniformly across all imaginary quadratic fields. Suppose a single similarity places the set inside the ring of integers of an imaginary quadratic field, possibly varying with n, with lattice-coordinate diameter at most n^C. The field norm of every nonzero displacement is its positive integral squared length s≤n^{2C}. Each displacement gives a principal ideal of absolute norm s. For any rational prime power p^a exactly dividing s, there are at most a+1 choices of ideal exponents: that many if p splits, at most one if p ramifies or stays inert. Unique factorization of ideals proves that at most τ(s) ideals have that norm, irrespective of the class number. Each such principal ideal has at most six generators, since an imaginary quadratic field has at most six units. Consequently B≤6 max_{1≤s≤n^{2C}}τ(s)=n^{o(1)}, and the finite theorem gives R≥n^{1−o(1)} uniformly in the field. The same applies to every order inside such a field. No assumption of unique factorization of elements is necessary here.
