# Almost a full exponent of excluded base projections in every large even dimension

For every fixed ε>0 and all sufficiently large integers m, put Q=2ᵐ. There are at least **Q^(1−ε) distinct nonfixed reciprocal pairs of Frobenius orbits** of power permutations of GF(Q²) satisfying the following conclusions.

* At increment one, the output one has at least **6m+4 inputs** for each permutation.
* The binary Hamming weight of each member of each reciprocal pair is at least (1/2−ε)m.
* The signed rational height of the base exponent modulo Q−1 **exceeds Q^(1/2−ε) at every Frobenius rotation**, for both members of the pair.
* Representatives of both members have signed torus height modulo Q+1 greater than Q^(1/6).

In fact the construction supplies Q^(1−o(1)) inequivalent base projections, so the size of this family does not depend on counting many lifts of only a few base classes. Signed rational height means the least max(i,j) among coprime positive integers i,j with i≡±sj modulo the specified modulus for residue s. The statement provides many excluded powers, while the number of admissible orbits remains an open classification.

## Rational base exponent and two Artin–Schreier equations

Set M=Q+1 and N=Q²−1. Take coprime positive odd integers a,b, each coprime to N, and prescribe the base exponent s≡−a/b modulo Q−1. On the two-dimensional norm-one torus seek ordered points satisfying

    (u+u⁻¹)ᵃ (v+v⁻¹)ᵇ = 1.                                  (1)

Write h(u)=u+u⁻¹. Since gcd(a,b)=1 the two nonzero invariants admit a unique parameter z with h(u)=zᵇ and h(v)=z⁻ᵃ. This follows directly from a Bézout relation between a,b. With X=1/(u+1) and Y=1/(v+1) the geometric function field is

    X²+X=z⁻ᵇ,       Y²+Y=zᵃ.

The first cover has genus (b−1)/2 and splits above infinity. Over its two places at infinity the second right side has poles of odd order a, so the second extension has degree two and different exponent a+1 at each of the two places. It is unramified elsewhere. Riemann–Hurwitz gives genus a+b−1 for the normalized complete curve. This also proves geometric integrality.

At z=∞, X or X+1 vanishes initially to order b; the second cover ramifies of degree two. Thus the zero and pole divisors of u=(X+1)/X are supported at one point each, of order 2b. Similarly the zero and pole divisors of v lie above z=0 and have order 2a each. The four points are distinct.

For α,β dividing M adjoin xᵅ=u and yᵝ=v. The four divisors make the first extension have degree α. It splits over the zero of v, where u=1, so the second extension still has degree β. Here both gcd(α,2b) and gcd(β,2a) are one. The two branch points for each coordinate have the corresponding full tame index. Riemann–Hurwitz gives the cover genus

    1+αβ(a+b)−α−β.

The non-split torus rational form and the absence of rational boundary points follow by parametrizing each circle coordinate by (t+γ)/(t+γᴽ) with γ∈GF(Q²) outside GF(Q), as in the [all-even-degree divisor-cover proof](ALL-EVEN-DEGREES.md). Let N_(α,β) count circle pairs satisfying (1) with u an α-th power and v a β-th power. Every such pair has αβ rational lifts. Hasse–Weil bounds its difference from (Q+1)/(αβ) by 2(a+b)√Q.

Put θ=(φ(M)/M)² and W=4^ω(M). Double Möbius inversion over α,β|M shows that the number of primitive ordered pairs, with both coordinates of full order M, is at least

    (Q+1)θ − 2(a+b)W√Q.

Each primitive pair gives a unit r modulo M by v=uʳ. As b is invertible modulo Q−1, relation (1) implies h(v)=h(u)ˢ in the base field. The exponent d with residues s and r therefore has derivative output one at x=1/(1+u): the squared trace-one output is h(v)/h(u)ˢ. Full order M forces the degree of x to be 2m. The Frobenius and Möbius orbit argument in the [inverse-base proof](PRIME-HALF-DEGREES.md) supplies 6m+4 distinct inputs. The compositional inverse has the same identity-fiber size.

## Removing low torus heights while retaining each base

Set T=⌊√Q θ/(32W)⌋. For a,b≤T, the primitive count is at least 7Qθ/8. A given slope r with signed torus height at most H supplies a nonconstant character uⁱvʲ=1 on the pair, with |i|,|j|≤H. Its pole divisor on the curve has degree 2b|i|+2a|j|≤4TH. The four disjoint supports ensure the character is nonconstant. At most 2H² full slopes have such a reduced representation. Thus they account for at most 8TH³ primitive pairs. With H=⌊(Qθ/(64T))^(1/3)⌋ this is at most Qθ/8. Every eligible pair of small coprime a,b therefore gives some excluded unit slope with height greater than (Qθ/(64T))^(1/3)≥Q^(1/6). Reciprocating the chosen representative preserves signed torus height.

## Counting base classes and forcing binary weight

For growing n, ω(n)=o(log n), since n≥(ω(n)+1)!. Also φ(n)/n≥2^(−ω(n)). It follows that T=Q^(1/2−o(1)). Choose a,b as distinct odd primes ≤T that do not divide N. There are T^(1−o(1)) such primes. For completeness the elementary lower estimate π(x)≫x/log x follows because the middle binomial coefficient at 2k is at least 2^(2k)/(2k+1). Its valuation at any prime ℓ is at most ⌊log_ℓ(2k)⌋ by the factorial valuation formula, so the same coefficient is at most (2k)^π(2k). Removing the prime divisors of 2N costs only O(m) primes.

The ordered reduced fractions a/b give Q^(1−o(1)) **distinct** base residues: if ab′≡a′b modulo Q−1 then the products are strictly smaller than Q−1, hence are equal integers. Coprimality then gives a=a′ and b=b′.

Several exceptional sets can now be removed cheaply. It suffices to treat 0<ε<1/2. There are at most Q^H₂(1/2−ε) binary m-bit integers of weight at most (1/2−ε)m, where H₂ is the binary entropy function and H₂(1/2−ε)<1. This standard binomial sum bound follows by expanding (1+x)ᵐ with x=(1/2−ε)/(1/2+ε). Inversion is a bijection of the units, so deleting both those base residues and their inverses still costs Q^(1−c) for some c>0 depending only on ε. Reducing an ambient binary word modulo Q−1 by cyclic carries cannot increase its weight. This gives the asserted weight for both members and their rotations.

At most 2m Q^(1−2ε) base residues have a Frobenius rotation with signed reduced height at most Q^(1/2−ε). Its numerator and denominator give at most 2 Q^(1−2ε) possible slopes before rotation. The inverse has the same height after the corresponding inverse rotation. Finally a base whose reciprocal belongs to its own Frobenius orbit must satisfy s²≡2ʲ modulo Q−1 for some 0≤j<m. This removes at most m·2^ω(Q−1) residues, using the two-root bound over each odd prime-power factor.

After these deletions Q^(1−o(1)) base residues remain. A base Frobenius orbit has at most m representatives, and reciprocation pairs at most two base orbits. Dividing by 2m preserves Q^(1−o(1)). This gives the stated Q^(1−ε) lower bound for sufficiently large m.

The [finite checker](rational-base-check.mjs) checks all 294 divisor-cover estimates and the exact primitive-pair Möbius sums across 20 choices of coprime numerator, denominator and binary degree. In the 18 cases with a primitive pair it reconstructs a concrete ambient exponent and directly verifies the entire 6m+4 input set. [Replay output](rational-base-output.jsonl).
