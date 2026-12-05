# Uniform gaps between pairs that evade odd-prime covers

Let k distinct odd primes be given, with an arbitrary forbidden residue a_p for each prime. Fix one of the two A154258 input parities. If some admissible pair escapes all these residue classes, then **every two index intervals of length B(k) = 6·3^k, starting at indices at least 2, contain an escaping pair**, with its first index in the first interval and its second in the second. A pair escapes if F_s+F_t² differs from a_p modulo every specified prime. The bound is independent of the primes, their Fibonacci periods, the chosen residues, and the interval origins.

For k=35 the two-parity exclusion at `dfe281c4333859ddb4b6d28e053fa31eab26d9ed` supplies the initial escaping pair for every choice of residues. Write B=300189270593998242. Any two B-term index intervals now suffice. In particular, every integer
$$
n\ge F_{B+1}+F_{B+1}^2+3
$$
has at least **36 distinct least prime factors** among admissible odd residuals, already using indices in [2,B+1]. Any selection of one divisor prime per residual has the same cardinality lower bound. This is an explicit threshold obtained directly from the generic argument, independent of the earlier finite hitting-set compactness proof.

## One coordinate has at most two forbidden classes per prime

Extend the Fibonacci recurrence to integer indices. Fix s≡s₀ and t≡t₀ modulo 6 at an escaping pair. These congruences preserve the parity of each Fibonacci number and the parity of each index. In the field with p elements put x=F_i and y=F_{i+1}. Cassini's identity is
$$
y^2-xy-x^2=(-1)^i.
$$
As i runs through a fixed phase modulo 6, the Fibonacci pair runs around a single finite cycle under six repetitions of (x,y)↦(y,x+y). For fixed x, the displayed quadratic allows at most two y. Therefore a fixed value of F_i occurs on at most two residue classes of the phase parameter, of a common modulus (the length of that cycle).

For F_i², identify (x,y) and (−x,−y). The six-step map and its inverse commute with simultaneous negation, so the sign classes also trace a single cycle. For a fixed nonzero value x² there are at most two choices of x, opposite in sign. Each state class has a representative with the same chosen x, and then at most two y are possible. For x²=0 there is just x=0 and again at most two states even before the quotient. Thus F_i² assumes each value on at most two parameter classes modulo the length of its sign-quotient cycle. These arguments include p=5.

## A nonempty one-dimensional complement meets every 3^k consecutive terms

For each prime let d_p be the relevant cycle length and C_p its list of forbidden residues in the phase parameter, of size at most two. Let z_p=exp(2πi/d_p). The complex-valued sequence
$$
G(j)=\prod_p\prod_{r\in C_p}(z_p^j-z_p^r)
$$
is nonzero precisely at the escaping indices. Each prime contributes a polynomial of degree at most two in z_p^j. Multiplication gives at most ∏_p(1+|C_p|)≤3^k exponential terms. After collecting equal bases and deleting zero coefficients write G(j)=Σ_{h=1}^m c_h λ_h^j with nonzero distinct λ_h. If it vanished at m consecutive indices beginning at j₀, the Vandermonde matrix (λ_h^i) for 0≤i<m would annihilate (c_h λ_h^{j₀})_h. Its determinant is nonzero. Hence a sequence with an escape cannot vanish on 3^k consecutive indices. This also covers k=0. The shared period of the two residues contributed by one prime is what permits the factor 3.

## Passing to rectangles, positive proportions and matchings

Starting with an escape (s₀,t₀), keep t₀ fixed and choose s in the requested interval using the ordinary-fiber bound for the targets a_p−F_{t₀}². There are exactly 3^k indices of the prescribed phase in every 6·3^k consecutive indices. Now keep that s fixed. Since (s,t₀) is an escape, the squared-fiber bound for a_p−F_s gives a t in the second interval. The parity and original odd-summand condition persist.

An S-by-T rectangle contains at least floor(S/B)·floor(T/B) escaping index pairs by partitioning into disjoint B-by-B boxes. It also contains a matching of size at least min(floor(S/B), floor(T/B)) with both coordinates strictly increasing, by using the diagonal boxes. These assertions hold separately for every prime assignment, including a different assignment for every integer n.

To translate to divisors, set a_p=n mod p. In any rectangle whose shifts are all at most n−3, the appropriate parity makes all tested residuals odd and ≥3. If the union of the chosen prime divisors had at most 35 elements it would hit every residual in that rectangle, contradicting the gap theorem. In 36 increasing pairwise coordinate-disjoint B-by-B boxes, choose one residual per box greedily, each time excluding all earlier chosen least prime factors. The result has *simultaneously* distinct least factors and strictly increasing linear and square indices. For larger rectangles the escaping proportion also permits deletion of zero sets of a fixed total degree: a nonzero bivariate polynomial of degree d vanishes on at most dL points of an L-by-L square. Whenever floor(L/B)^2>dL an escape survives.

## Reproducible finite tests

`fiber-audit.js` enumerates the six ordinary and sign-quotient cycles for each odd prime through 5000 and checks Cassini and the two fibre bounds. Across 668 primes the counts are 4,125,552 ordinary and 2,437,746 sign-quotient states. `two-prime-gap.js` exhausts all 129,660 two-prime, phase, value and orientation choices using the ten odd primes through 31. There are 476 identically covered configurations and 129,184 with an escape. The longest covered run is exactly 8. It occurs for F_{6j}², residues 4 modulo 5 and 13 modulo 17. The two cycles are (0,4,1,1,4) and (0,13,13); j=4 through 11 are covered and j=3,12 escape. Thus the 9-term one-dimensional guarantee is attained in this actual two-prime squared layer.

This is a mathematical proof with exact finite regressions. The k=35 numerical instantiation relies on the separate 384-branch proof. A residual with a new least prime factor can itself be composite.
