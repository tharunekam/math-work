# Large identity fibers in every sufficiently large even dimension

Write Q=2ᵐ, M=Q+1, and N=Q²−1. As m tends to infinity through **all integers**, at least

    Q^(3/4−o(1))

distinct nonfixed reciprocal pairs of Frobenius orbits of power permutations of GF(Q²) have **at least 6m+4 inputs at output one** for the derivative at increment one. The chosen member of each pair has a representative of binary weight at least ⌈m/2⌉ with signed torus height greater than Q^(1/6). The chosen representatives use Q^(1/2−o(1)) inequivalent base exponents. Even in the single prescribed base d≡−1 modulo Q−1 there are Q^(1/2−o(1)) nonfixed reciprocal pairs whose height is Q^(1/3−o(1)) or larger, with the same 6m+4 identity-fiber bound.

Here o(1) is in a lower bound: for every fixed ε>0 the first count is at least Q^(3/4−ε) for every sufficiently large m, and likewise for the stated square-root and height bounds. The base residue of an exponent is its residue modulo Q−1. The torus residue r is its residue modulo M and its signed height is the least max(a,b) over positive coprime a,b with a≡±rb modulo M. These are actual excluded orbit pairs, not a classification of the surviving exponents.

## Primitive points on all divisor covers

Choose an odd positive t coprime to N and use base residue −t. Write θ=(φ(M)/M)², W=4^ω(M), where ω is the number of distinct prime divisors. As in the [variable-base construction](VARIABLE-BASES.md), work on the circle-valued curve

    (u+u⁻¹)ᵗ(v+v⁻¹)=1.                                      (1)

For any divisors α,β of M let N_(α,β) count the ordered circle pairs satisfying (1) with u an α-th power and v a β-th power in the circle. The tame radical cover xᵅ=u, yᵝ=v has degree αβ and genus 1+αβ(t+1)−α−β. Indeed the underlying Artin–Schreier curve has genus t and four distinct geometric points supporting the zero and pole divisors of its coordinates. The orders are 2 for u and 2t for v. Thus α is coprime to the first orders and β to the second. The first radical splits at the zero of v, where u=1, so the second radical still has the full degree, also when α and β share prime factors. Riemann–Hurwitz gives the displayed genus. The earlier construction details the four divisors and their ramification.

For arbitrary m, choose any β₀∈GF(Q²) outside GF(Q). The non-split coordinate x=(z+β₀)/(z+β₀ᴽ) identifies the rational projective z-line with the norm-one circle. Frobenius inverts x, and similarly y. The normalization of the substituted curve is defined over GF(Q), and its boundary points cannot be rational because their image includes β₀ or β₀ᴽ on at least one coordinate line. Every permissible ordered circle pair has exactly αβ lifts on the open cover. Hasse–Weil therefore gives

    |N_(α,β)−(Q+1)/(αβ)| ≤ 2[1+αβ(t+1)−α−β]√Q/(αβ) ≤ 4t√Q.

Apply Möbius inversion on the two cyclic coordinates. The indicator that an element has full order M is the sum over α|M of μ(α) times the indicator that this element lies in the subgroup of α-th powers. Hence the exact count of ordered pairs of full generators satisfying (1) is Σ_(α,β|M) μ(α)μ(β)N_(α,β). Only W terms have nonzero coefficients. This gives the effective lower bound

    (Q+1)θ − 4tW√Q.                                           (2)

Each surviving pair determines a unique unit slope r modulo M by v=uʳ, and the Chinese remainder theorem combines r with −t. The real trace-one input x=1/(1+u) gives output one. This follows directly from the squared trace-one formula in the [inverse-base proof](PRIME-HALF-DEGREES.md). Because u has order M, its binary degree is 2m: it belongs to GF(Q²), while every proper divisor e of 2m satisfies e≤m and 2ᵉ−1<M. The same holds for x. Its Frobenius orbit is stable under translation by one, which acts as Q-th powering on that orbit. The six Möbius maps preserving the identity equation send it to three disjoint orbits of length 2m. The proof uses only the degree of x, the relation xᴽ=x+1 and the fact that a cyclic subgroup of S₃ containing a transposition has order two. The four inputs in GF(4) are additional. This proves the uniform 6m+4 bound whenever m≥2 and the point has degree greater than two.

## Explicit bounds for the count, weight and height

Put T=⌊√Q θ/(16W)⌋. For T≥1 and t≤T, (2) is at least 3Qθ/4. For one slope, pigeonhole in a rectangle supplies a relation a+rb≡0 modulo M with |a|≤⌈√(tM)⌉ and |b|≤⌈√(M/t)⌉, not both zero. The character uᵃvᵇ has pole degree 2|a|+2t|b|, so this slope accounts for at most 8√(tQ) points when Q≥16 and 1≤t≤T. This uses the disjoint coordinate divisors and remains valid for inseparable characters.

Set Hₜ=⌊(Qθ/(64t))^(1/3)⌋. At most 2Hₜ² signed-rational representations give slopes of height at most Hₜ: a reduced denominator representing a unit modulo M must itself be coprime to M. Each such slope accounts for at most 2(1+t)Hₜ points using its own short relation. Discarding them costs at most 8tHₜ³≤Qθ/8 incidences. Thus at least θ√(Q/t)/32 normalized Frobenius orbits remain for each t, including division by two for r and −r. Their heights exceed (Qθ/(64t))^(1/3)≥Q^(1/6) since W≥4.

For 1<t,t′≤T, the small odd base residues −t and −t′ are Frobenius-equivalent only if t=t′. Indeed for a shift 1≤j≤m/2, 2ʲt is below Q−1 and even. For a larger shift use its inverse on t′. Also no two of the selected orbits, including an orbit with itself, are reciprocal: that would force tt′≡2ʲ modulo Q−1, where 0≤j<m. The positive odd tt′ is smaller than Q−1 and greater than one. The residue −t is the m-bit complement of t, and T≤√Q/64 ensures t has at most ⌊m/2⌋ bits. Thus its weight is at least ⌈m/2⌉. Cyclic carry reduction modulo Q−1 cannot increase binary weight, proving the ambient bound for the chosen member.

By inclusion–exclusion, the number of integers 1<t≤T coprime to 2N is at least

    S = T φ(2N)/(2N) − 2^ω(2N) − 1.

For T≥1 the construction gives at least max(0,S) θ√(Q/T)/32 separate nonfixed reciprocal pairs. This displays all numerical constants without requiring an asymptotic totient estimate. For any growing n, ω(n)=o(log n), for instance because n≥(ω(n)+1)!. Also φ(n)/n≥2^(−ω(n)). It follows that W=Q^o(1), θ=Q^(−o(1)), T=Q^(1/2−o(1)) and S=Q^(1/2−o(1)). The count thus exceeds Q^(3/4−o(1)) in the asserted sense.

For t=1 use the same count and H₁ above. At least θ√Q/32 signed slopes remain. A reciprocal-fixed signed slope satisfies r²≡1 or −1 modulo M. Each equation has at most two roots per odd prime-power divisor, so at most 2^(ω(M)+1) slopes need discarding. Half the remaining count gives the fixed-base assertion.

The [finite verifier](all-even-check.mjs) enumerates 382 divisor covers for 21 choices of degree and base in 4≤2m≤18, including even and odd m. It checks each individual point-count inequality, equality in the primitive-pair Möbius formula, and the full 6m+4 projective input set for the eighteen cases where it finds primitive pairs. [Replay output](all-even-output.jsonl).
