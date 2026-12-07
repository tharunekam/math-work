# Secondary logarithmic orders of the two Jacobsthal functions

Let A₊ and A₋ be the upper and lower limits of log(Y(x)/x)/loglog x as x tends to infinity. Let B₊ and B₋ be the corresponding limits of log(h(k)/k)/loglog k, with h the genuine uniform Jacobsthal function. Interpret infinity as an allowed value. The primorial lower bound gives A₋≥1 and B₋≥2. The finite W388 packing comparison plus the one-dimensional upper sieve yield

    A₊+1 ≤ B₊ ≤ 2A₊+1,       A₋+1 ≤ B₋ ≤ 2A₋+1.

This is an exponent comparison at the secondary (power of a logarithm) scale, not an existence claim for either normalized limit. It follows from the previously established finite framework and the uniform input above; it is presently a mathematical deduction, not a separate Lean theorem.

Between successive primes p_k and p_(k+1), the value Y(x) stays constant. Since p_(k+1)/p_k→1, the upper and lower limits A may be computed on p_k. The elementary primorial comparison Y(p_k)+1≤h(k) and p_k∼k log k therefore give each A+1≤B. For infinite B the corresponding inequality is automatic. For finite B the denominator change loglog(p_k)=loglog k+o(1) preserves the finite limiting quotient, and an unbounded quotient stays unbounded.

For the upper-limit opposite direction, put H=h(k)−1 and F=H/k. The known bounds give (log k)^(3/2)≤F≤k for large k. Take z a sufficiently large fixed constant times k√(F log k/log F). The sifted compression gives Y(z)≥H, hence

    log(Y(z)/z) ≥ (log F−loglog k+loglog F)/2−O(1).

Uniformly in this range loglog z / loglog k→1. If B₊ is finite, take a sequence where log F/loglog k→B₊; the final loglog F term is o(loglog k) on this sequence. The result is A₊≥(B₊−1)/2. If B₊=∞, the same sequence gives A₊=∞.

For the lower-limit comparison, if A₋ is infinite the claimed upper bound on B₋ is automatic. Otherwise take z→∞ with log(Y(z)/z)/loglog z→A₋, put u=⌊z/2⌋ and J=⌊(Y(z)+1)/u⌋+1. Along this sequence J=(log z)^(A₋+o(1)), and the primorial lower bound ensures 256≤J≤u eventually. Write D=π(z)−π(u) and k=⌊D log J/(34 J)⌋. This tends to infinity, since D∼z/(2log z). If h(k)>Y(z)+1, the exact comparison with H=Y(z)+1 yields H≤Y(z), a contradiction. Thus h(k)≤Y(z)+1, while loglog k∼loglog z. Taking logarithms of h(k)/k gives at most (2A₋+1+o(1))loglog z. This proves the assertion for B₋. The cutoff sequence is chosen separately for the lower and upper limits.

The previously written fixed-power packing implication and near-linear uniform bounds are recorded in W388's Packing.md and Comparison.md. The currently staged SiftedCompression.lean supplies the explicit donor sieve constant on arbitrary H. The earlier 4.33.1 native PackedCompression.lean gives the underlying finite clipped-diameter transfer; it passed run 47660931847. The cutoff primes and k remain integers throughout, and changes bounded by one vanish in all displayed limits.
