# Overlapping Gaussian orientation classes: exact gcd decoding and pinned separation

Research only; exact root remains open. This geometry uses the SAME split prime blocks in both colors, rather than the previous disjoint coprime moduli A=QU, B=PV. No global radial locking is assumed.

## Exact theorem
Let P=product p_j^k_j be odd, with distinct split rational primes and fixed Gaussian factors pi_j of norm p_j. For a word a with 0<=a_j<=k_j set
    alpha_a=product pi_j^a_j bar(pi_j)^(k_j-a_j).
Use arbitrary multiplier masks U_a,V_b of nonzero Gaussian integers with norms coprime to P. Take A=union alpha_a U_a, B=union alpha_b V_b, with disjoint points, all multipliers in the radius-r disk. Different word classes are disjoint by unique factorization. Define the mismatch product D(a,b)=product p_j^|a_j-b_j|.

For EVERY actual mixed squared label L=N(alpha_a u-alpha_b v),
    gcd(L,P)=P/D(a,b).
Indeed write alpha_a=g h, alpha_b=g bar(h), where g is their common Gaussian factor formed by taking minimum exponents, N(g)=P/D and N(h)=D; h and bar(h) are coprime. Then
    L/(P/D)=D(N(u)+N(v))-h^2 u bar(v)-bar(h)^2 bar(u) v.
At each p|D, reduce this identity modulo the Gaussian prime of h over p. Exactly one cross term is nonzero, since all multipliers are coprime to P. Therefore p does not divide the rational integer quotient. At p not dividing D the common factor already contributes its full selected exponent. This proves the exact gcd identity, including arbitrary exponents. This is an actual attained-label invariant, not an upper envelope.

If at a fixed pin alpha_a u two targets in the SAME word class b have equal labels, subtraction gives
    D(N(v)-N(v'))=h^2 u bar(delta)+bar(h)^2 bar(u) delta,
where delta=v-v'. As h divides D and gcd(h,bar(h)u)=1, h divides delta. Also equality of integer squared distances forces N(alpha_b delta) even: modulo 2, N(x+iy) = x+y, so equal distances have target coordinate sums congruent modulo 2. Since N(alpha_b)=P odd, N(delta) is even. Consequently (1+i)h divides delta, and for distinct targets
    2D | N(delta),   2D <= N(delta) <= 4r^2.
In particular all within-class labels at a pin are distinct if D>2r^2. The factor two is necessary: P=5, h=1+2i, u=-i, v=1-i, v'=2i have coprime multiplier norms, equal positive labels 13, and N(delta)=10=2D. P=13,17,65 also admit exact sharp examples in the stress notes. This is genuine equal-distance separation.

In a single actual pinned fiber within class b, all multiplier points lie in a translate of the lattice (1+i)h Z[i], and on one Euclidean circle (scaling by alpha_b). If m>=2 points are on the circle, their cyclic convex polygon has perimeter at most 8r: each coordinate has total variation at most 4r, and each chord length is at most the sum of absolute coordinate increments. This includes a two-vertex segment traversed twice. Each chord has length >=sqrt(2D). Thus m<=8r/sqrt(2D). A separate rotated-square lattice packing bound is m<=(1+floor(2r/sqrt(2D)))^2. Let c(D) be 1 for D>2r^2 and otherwise the minimum of these two integer upper bounds, at least 1.

For binary extreme words a_j in {0,k_j}, the gcd decoder determines the target word uniquely at each fixed pin: mismatch bitmask is a XOR b. Different target words therefore have disjoint actual pinned palettes. For ANY pin in class a,
    K >= sum_b ceil(|V_b|/c(D(a,b))).
The analogous bound holds in the other color. For interior exponent words, group the sum by mismatch products and take the maximum within each group instead; different directions with the same absolute difference are not asserted disjoint.

## Consequence for full parity masks
Take squarefree P, s selected primes, all even-parity words in A and odd-parity words in B, with equal multiplier quota m at every word. n=2^(s-1)m. If s even, complement pairs odd words with odd words, so for any pin at least half of target words have D>=sqrt(P). For s odd>=3, flip all except the smallest prime, an even number of bits; each paired product of D's is >=P/p_min, so at least half have D>=sqrt(P/p_min). Hence
    2r^2 < sqrt(P) (s even), or 2r^2 < sqrt(P/p_min) (s odd)
implies K>=n/2. This excludes a polynomial multiplier radius approaching exponent 1/4, in a different overlapping-prime model, with no radial lock or density assumption. The strict inequality is important.

With the SAME multiplier set U on every word in both colors, an exact class-pair normalized label depends only on the mismatch set S, orientations on S, and ordered multipliers. The common factors disappear from the normalized expression and contribute only their norm P/D. For s even, every allowed S has odd size and is proper. All 2^|S| orientations can be realized by choosing a common coordinate to enforce even parity of a. Conjugate orientations give identical class palettes by swapping u,v. Thus the actual complete palette is a disjoint union over odd S (gcd decoder), each a union over 2^(|S|-1) representatives of actual class-pair palettes, and
    K <= m^2 (3^s-1)/4.
This is a rigorous upper bound on real labels, not an equality claim for the union. It explains substantial symmetry reuse versus a split-coordinate control but is not o(n/sqrt(log n)). In particular the pin obstruction applies in the stated small-radius regime. Whenever U contains two different norms and S is proper, swap u,v and flip the orientations on S plus one common coordinate; this produces a distinct edge with the same label and exchanged ordered radial indices. Thus global radial locking genuinely fails.

For arbitrarily separated prime blocks with growing sum log(p)/p, choose s even, using the divergence of the split-prime logarithmic harmonic sum. The norm radius of the physical masks is <=r sqrt(P), so fixed r or r=o(sqrt(P)) is genuinely subperiod relative to P. If U contains 1,2,3, all coprime to P (split primes >=5), gcd of the complete spectrum is precisely 1: fixing any pin and a target word and taking these three multipliers gives second difference 2P, so the spectrum gcd divides 2P. Every selected prime is omitted by some actual edge with S={p}; the edge with multipliers 1,2 has odd label, eliminating 2. This also excludes a common nonunit Gaussian similarity factor. This infinite family has growing weighted prime mass, but the exact pinned lower bound excludes it when r below the threshold.

## Class-pair displacement multiplicity (distinct from pinned multiplicity)
For a fixed class pair, after dividing out g, a vector h u-bar(h) v may have several representations. Equality of vectors forces u-u' divisible by bar(h) and v-v' divisible by h. Each set of u for a given vector therefore has at most (1+floor(2r/sqrt(D)))^2 points; v is then determined. This has no parity gain since it concerns equal vectors, not distinct targets at a fixed pin. If D>4r^2 all class-pair vectors are distinct. The quotient label is <=4r^2 D, so the classical Gaussian divisor bound gives at most 4 tau(L/(P/D)) possible quotient vectors per label. This yields a second, actual class-pair palette lower bound, useful for polynomially dense multiplier classes. Neither divisor envelope is being reported as the attained palette.

## Checks
overlap.mjs enumerates all mixed edges in 12 balanced configurations, four separated-prime pools and three tag partitions. The controls preserve each endpoint radius multiset, multiplier mask, prime set, number of words and class quotas, but change which words are assigned to the colors. All are primitive and subperiod; all include nonconstant multiplier radii. Parity cases n=48,128,192,512 have K=944,5097,11513,46592; best respective sampled split controls 1197,6882,15548,62208. Many actual radial conflicts occur, but no pin has more than two targets per label. These are not comparisons to optimal ordinary lattices. Same-worker proof review and independent arithmetic implementation, not an external mathematical reviewer. The full number-theoretic theorem is not a Lean result.
