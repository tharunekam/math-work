# Majority-ideal masks and a stronger actual second-moment obstruction

Research-only, generation 12, lts-w32-20261205t125548z. The balanced asymptotic root is still open.

## Positive construction attempt

Take an odd number k=3,5,7 of distinct split primes p_i, select one Gaussian prime pi_i above each p_i, and form all ideals I_S=(prod_{i in S} pi_i) for subsets S of size (k+1)/2. Use finite masks in the union of those ideals, with opposite x+y parity so the colors are disjoint. Each point carries one generating tag S. Every pair of tags has a common index, so each actual cross-difference is divisible by at least one chosen Gaussian prime. The rational norm is divisible by every rational prime in the intersection of the two assigned tags. This is a genuine intersecting-code construction with pair-dependent divisors, not the four-edge graph of generation 11 and not a complete CRT-period mask.

The attached deterministic program enumerates both the globally nearest parity masks and round-robin tag quota masks, two conjugation patterns and two tie orders, for six separated-prime tuples and five balanced sizes 8,16,32,64,128: 240 configurations. The nearest prefix of each tag is complete: a coefficient point outside [-R,R]^2 has squared norm at least N(I_S)(R+1)^2, strictly greater than the final retained norm by the checked assertion. Retaining n distinct candidates per tag is enough for nearest-union selection and for quota selection, because fewer than n previously chosen points cannot exhaust any n-element list. Opposite parity gives disjoint colors. Every ordered pair is counted in the actual palette; all chosen tag intersection divisors are checked. A separate BigInt calculation using expanded dot products reproduces every full multiplicity map, not only cardinalities. This is independent arithmetic reproduction by the same worker, not independent human review or a separate implementation of mask selection.

The ordinary nearest parity grid reference counts are 5,8,15,30,55. In the six prime tuples the best counts at n=128 are 430,577,1204,1392,1179,1725, respectively, from all eight finite choices per tuple. 140 of 240 spectra have gcd one. None of the 240 improves its corresponding grid reference; the only ties in the tested scopes use a common divisor. This is not an exhaustive search over other shapes, tags, translations or planar sets. Data include all counts, vector-palette counts, max multiplicities, heights and winning coordinates, and small winning spectra. Larger spectra are exactly reproducible from the saved source.

## Actual palette obstruction via a second moment

Let A',B' be two nonempty disjoint integer Gaussian masks in ideal cosets of I,J. Let G=I+J, K=I intersect J, g=N(G); suppose their actual differences belong to G and all squared lengths are at most X. For the translated coset case this needs the explicit difference-offset condition, not merely membership in separate cosets. If m_A=|A'|, m_B=|B'|, the generation-11 packing argument bounds each individual vector representation count by R=(1+2 min(d_A,d_B)/sqrt(N(K)))^2, with d_A,d_B the diameters. If D denotes the actual squared palette of this pair, and r_2(t) counts ordered signed integer representations, then

    m_A m_B <= R sum_{t in D} r_2(t/g)
    (m_A m_B)^2 <= R^2 |D| sum_{1<=u<=X/g} r_2(u)^2.

The first inequality counts all ordered pairs by norm and uses division by a generator of G, not a scalar divisor-envelope assumption. The second is ordinary Cauchy-Schwarz. All t in D are positive multiples of g. Since R controls the actual vectors, this is an actual-palette bound.

Elementary second moment: for real Y>=1, sum_{1<=u<=Y} r_2(u)^2 counts pairs z,w of nonzero Gaussian integers with equal norm at most Y. Pick a Gaussian gcd d, write z=d a,w=d b with gcd(a,b)=1. From a*conj(a)=b*conj(b), coprimality implies a divides conj(b). Equality of norms implies b is an associate of conj(a), so at most four choices for b for each a. Therefore the count is at most four times the number of pairs (a,d) of nonzero Gaussian integers with N(a)N(d)<=Y. The number of nonzero Gaussian integers of norm <= T is O(T) for T>=1, by the enclosing square. Grouping a into dyadic norm intervals gives sum_{0<N(a)<=Y} 1/N(a)=O(log(2Y)). Thus the second moment is O(Y log(2Y)), with absolute constants, without a prime distribution hypothesis.

Consequently

    |D| >= c (m_A m_B)^2 / (R^2 (X/g) log(2X/g)).

This complements rather than replaces the maximum-representation bound from generation 11.

## Consequence for growing separated prime blocks

For two distinct majority tags S,T, let P_A=prod_{i in S minus T} p_i, P_B=prod_{i in T minus S} p_i, P=max(P_A,P_B). Let A',B' have at least c_0 n points, each contained in the origin-centered disk of radius C sqrt(n N(I_S)), C sqrt(n N(I_T)) respectively, with C,c_0 fixed. This includes macroscopic nearest-tag clusters and quota tag clusters when the corresponding tags really have macroscopic populations. After dividing by G, their norm budget X/g is at most 4 C^2 n P, while N(K)=g P_A P_B and the minimum diameter squared is O(n g min(P_A,P_B)). Hence R=O(1+n/P) uniformly. For 1<=P<=n, substitution gives

    |D(A',B')| >= c' n P / log(2nP).

In particular P/sqrt(log n) tending to infinity forces the full balanced palette to be asymptotically larger than n/sqrt(log n), even for slowly growing residual primes. This closes a subpolynomial residual-product regime not addressed by the previous crude maximum-r_2 argument. For P>=n with polynomial coordinate height, the old maximum-r_2 bound gives n^(2-o(1)); no assertion for superpolynomial height is made. This consequence requires a macroscopic mixed-tag block, not merely many rare tags. The case P=O(sqrt(log n)), growing tag alphabets without any macroscopic block, or more general non-ideal masks remains unresolved.

## Review and formalization boundary

The Gaussian gcd step uses the Euclidean domain Z[i] and equal positive norms; no zero difference appears by disjointness. For S,T with equal prime orientation the product formulas for the sum and intersection of principal squarefree ideals follow directly from unique factorization. The upper budget X/g follows from the triangle inequality and the origin-centered radius hypothesis; no hidden translation is allowed here. The Cauchy-Schwarz estimate uses the sum over actual represented norms, then enlarges to all positive integers only to upper-bound the second moment. All constants depend at most on C,c_0, and the lattice-counting absolute constant. This mathematical argument has been self-reviewed; no independent human review or Lean proof of Gaussian UFD/second moment is claimed.

Three new elementary Lean statements (majority tag intersection, exact injective vector palette count, second-moment algebra) are appended together with the seven previously staged circumcenter and edge-packing lemmas. The pinned research checker must compile and audit them before they can be called kernel verified. The verified 426-declaration receipt remains the baseline. No root publication.
