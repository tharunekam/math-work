# Erdős 241: exact discrete spectral constraints

Date: 2026-12-04. Worker w34. Root theorem remains IN_PROGRESS with one explicit sorry in the excluded root skeleton. This is a research checkpoint, not a claimed solution or novelty assertion.

## 1. Fourier conventions and exact identities

Let A be a B3 set of size m in a finite cyclic group G of order M. Here B3 means uniqueness of three-term multisets modulo M, not merely uniqueness over the integers. Put

r(t)=#{(a,b)∈A²:a−b=t},
R(t)=#{(a,b,c,d)∈A⁴:a+b−c−d=t},
F(ξ)=Σ_{a∈A} exp(−2πi ξa/M), Q(ξ)=|F(ξ)|².

Write U ⋆ V(ξ)=(1/M)Σ_η U(η)V(ξ−η) for normalized convolution on the dual group. Unnormalized spatial convolution has Fourier transform equal to a pointwise product; a spatial pointwise product has Fourier transform ⋆.

The repeated-sum condition implies

r(0)=m, r(t)=1 for t∈D\{0}, and r(t)=0 otherwise,
R(0)=2m²−m, R(t)=4m−4 for t∈D\{0},

where D=A−A. Consequently, pointwise in the spatial variable,

r²=r+(m²−m)δ0,
rR=(4m−4)r+(2m³−5m²+4m)δ0.

Fourier transformation gives, for every ξ,

Q ⋆ Q(ξ)=Q(ξ)+m²−m,
Q ⋆ Q²(ξ)=(4m−4)Q(ξ)+2m³−5m²+4m.

These are joint identities over all frequencies. Their ξ=0 instances contain the usual second and third energy moments, but those single moments discard most of the equalities.

Define the frequency polynomial

K=Q²−(4m−4)Q+(2m²−3m).

Its inverse Fourier transform is 1_{G\D}R, which is nonnegative and disjointly supported from r. Thus K is positive definite and Q ⋆ K=0. Positive definite does not mean K is pointwise nonnegative.

## 2. The Boolean factor must also be retained

The Fourier coefficients F come from one indicator function. The identities 1_A²=1_A and

1_A · (1_A*1_A*1_{−A})=(2m−1)1_A

give

F ⋆ F=F,
F ⋆ (FQ)=(2m−1)F.

For the second spatial identity, at x∈A all solutions a+b−c=x satisfy a+b=x+c. B2 uniqueness gives a=x,b=c or b=x,a=c, with the all-equal tuple counted once. Hence there are exactly 2m−1 solutions.

A relaxation that retains only Q≥0 or a positive semidefinite Gram matrix omits this Boolean phase compatibility. It cannot be assumed that an admissible abstract Q factors as |F|² with an inverse Fourier transform equal to an indicator.

## 3. What three energy moments actually imply

Assume m>0. Let λ=m³/M, X=Q/m, and E_*=(1/M)Σ_{ξ≠0}. Directly removing the principal character gives

E_*X=1−λ/m²,
E_*X²=2−1/m−λ/m,
E_*X³=6−λ−9/m+4/m².

Therefore

E_*[X(X−2)²]
 = 2−λ+(4λ−5)/m+(4−4λ)/m².

The left side is nonnegative. For fixed δ>0, the fraction of nonprincipal frequencies with X≥δ and |X−2|≥δ is at most the right side divided by δ³. Thus an asymptotic λ→2 forces the nonprincipal spectral distribution toward equal mass at 0 and 2. The elementary third-moment inequality allows that distribution: its moments are 1,2,4.

To obtain the desired cyclic coefficient λ≤1 by this route would require an additional argument giving E_*X³≥5−o(1). That statement is not proved here. Merely writing it as a spectral condition does not solve the underlying open extremal problem. Also, a cyclic coefficient-one result alone does not transfer to the integer coefficient-one statement by reduction modulo M>3N: that embedding incurs a factor near 3.

## 4. A broader graph relaxation admits the two-point limit

Amarra, Jin and Praeger, “On locally n×n grid graphs,” arXiv:1903.07931v2, Theorem 1.2 and Construction 3.1, provide graphs for odd prime powers n with order (n²+1)(n+1)/2 and intersection array (n²,(n−1)²,1;1,2(n−1),n²):
https://arxiv.org/pdf/1903.07931

The following spectral conclusions are our algebraic derivation from that array, not additional quoted theorems. If B is the adjacency matrix, the eigenvalues are n²,n,−1,−n, with multiplicities 1,f,n²,f and f=(n²+1)(n−1)/4. The tridiagonal intersection matrix has characteristic polynomial

(x−n²)(x−n)(x+1)(x+n).

For the positive semidefinite matrix C=B+nI, the nonprincipal eigenvalues normalized by n are 2,1−1/n,0. Their moments tend 1,2,4,8, and n³/|V|→2.

Even the leading positivity condition above survives. The matrix polynomial

C²−(4n−4)C+(2n²−3n)I

has entries n on the diagonal, 2 on edges, 2n−2 at distance two, and 0 at distance three. It is entrywise nonnegative. Its entrywise product with C is not zero: each row sums to 3n², which is lower order than the cubic scale of the mixed-moment identity. Thus replacing exact disjointness by an asymptotically vanishing normalized error still permits this example.

These are not B3 Cayley graphs. They have full grid neighborhoods, can have long cycles in common-neighbor graphs, and no Boolean circulant factor is supplied. The example only rules out proposed proofs that forget these distinctions.

## 5. Small deficits improve lower-order moment terms

Over ℤ, an odd off-difference value R(t) requires a doubly repeated representation 2a−2c=t. Doubling and B2 uniqueness show there is at most one such representation for a given t. Thus odd-valued shifts lie in 2·D, a set of at most m(m−1) nonzero points.

The Δ=2 dilation certificate in RESEARCH_BARRIERS.md also gives O(m²) shifts with R(t)=2m−2. Outside the union of these exceptions, the sharp integer bound and parity imply R(t)≤2m−4.

This statement transfers to prime cyclic groups p>2m, where doubling and all relevant small multipliers are injective. It must not be extended merely under an odd-modulus hypothesis: small dilations can have a large kernel, and the torsion saturation examples in RESEARCH_BARRIERS.md still matter.

Exact summation on D gives

Σ_{t∈D}R(t)=4m³−6m²+3m,
Σ_{t∈D}R(t)²=20m⁴−52m³+49m²−16m.

Before allowing the O(m²) exceptional shifts, using 2m−4 on the complement yields

2m⁵+8m⁴−24m³+19m²−4m.

Each exceptional shift contributes at most O(m) extra to this calculation, so

Σ_t R(t)²≤2m⁵+8m⁴+O(m³).

In prime cyclic groups as above, this becomes

E_*X⁴≤(2−λ)m+8+O(1/m).

The constant 8 matches the two-point distribution's fourth moment, so this calculation does not rule it out. In particular, no fixed leading improvement has been derived.

The next deficit Δ=4 cannot be reduced to the same small dilation into D. In the complementary-pair arithmetic-progression family recorded in RESEARCH_REPRESENTATIONS.md, R(1)=2m−4 but no relevant small multiple of 1 lies in D. The valid certificate lies in 2A−2A.

## 6. Four-point incidence information

In the B3 difference graph, an induced square in the neighborhood of 0 has vertices

a−c, a−d, b−c, b−d

for four distinct elements a,b,c,d∈A. It extends to an induced octahedron with the unique opposite vertex a+b−c−d. The B3 condition makes that vertex nonadjacent to 0 and makes the indicated diagonal pairs nonadjacent. Conversely, each four-cycle component of a common-neighbor graph corresponds to such a square.

There are 6·binom(m,4) such octahedra through each vertex, hence M·binom(m,4) in the finite group. This exact extension condition is absent from the full-grid graph model with long common-neighbor cycles. A quantitative density consequence strong enough for the target is still missing.

## Validation and remaining goal

The adjacent spectral-algebra-replay.py performs exact symbolic checks of the intersection matrix polynomial, its stated multiplicities and normalized moments, the spectral stability identity, and the fourth-moment arithmetic. It does not certify graph existence, all mathematical premises, or an infinite extremal theorem.

The next research task is to use exact Boolean phase compatibility or the four-point extension condition to derive a density inequality that survives at leading order. Scalar moments, weak profile limits and the broader positive semidefinite graph relaxation have now been explicitly separated from that missing argument.
