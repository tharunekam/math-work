# The sharp two-thirds bound for B₃ polynomial charts modulo an arbitrary integer

Fix d. Let Q≥2, let p₊ be its largest prime divisor, and let A be an ordinary B₃ subset of the integer labels Σⱼ wⱼ[fⱼ(t)]_Q defined in *PrimeDominanceForPolynomialCharts.md*. Write n=|A|. Uniformly in all polynomials, their degrees, all weights and all moduli,
```
n ≤ C_d (Q^(2/3)+p₊).
```
This also holds for a B₃ subset of the coordinate-vector chart modulo Q. Both terms are necessary in order of magnitude. The standard three moments already attain the two-thirds exponent at balanced squarefree moduli and at every large prime square and cube. At primes they have the full Q sites.

## The CRT bound with two unequal parts

The carry-colored bipartite graph from the preceding note has parts of sizes u,v with Q=uv, gcd(u,v)=1, at least n/2^d edges and girth greater than six. Any simple bipartite graph with these part sizes and no 4- or 6-cycle has
```
e ≤ C ((uv)^(2/3)+u+v).
```
If e<8max(u,v) this follows at once. Otherwise repeatedly discard any left vertex of degree less than e/(4u) or right vertex of degree less than e/(4v), with thresholds held fixed at their original values. At most e/2 edges disappear. Each remaining edge is the central edge of at least (e/(8u))(e/(8v)) simple paths of length three with prescribed endpoint sides. These paths have distinct endpoint pairs: two different such paths with the same endpoints give a 4- or 6-cycle. Thus e³/(128uv)≤uv, proving the estimate.

Factor Q into its pairwise coprime maximal prime-power blocks. If none exceeds Q^(2/3), there is a coprime splitting with both factors at most Q^(2/3). Use a block between Q^(1/3) and Q^(2/3) if it exists. Otherwise multiply blocks of size <Q^(1/3) until their product first reaches Q^(1/3); it remains below Q^(2/3). The graph estimate then gives n=O_d(Q^(2/3)). If a dominating block P>Q^(2/3) is prime, the same graph bound for Q=P W gives O_d(Q^(2/3)+P) (for W=1 use n≤Q directly). It remains to handle a dominant P=pᵏ with k≥2.

## Signed triples couple the Taylor restriction to the complementary factor

Write W=Q/P. Choose e=ceil(k/3), so k/3≤e≤k/2 for all k≥2. Fix t mod pᵉ, giving a class with r selected sites. Subdivide it by t mod W with occupancies s_w. In this one class count ordered proper signed triples a+b−c with b≠c in one W-subclass and a≠c arbitrary within the main class. Their number is (r−1)Σ_w s_w(s_w−1). Every actual signed integer sum has at most two such representations: if a+b−c=a'+b'−c', the ordinary B₃ condition identifies the positive triple multisets after transposition; the exclusions force c=c' and {a,b}={a',b'}. The same holds for a modular-vector B₃ row.

Modulo W the signed coordinate vector depends only on the parameter for a. Modulo pᵏ only the two scalar signed Taylor aggregates of degrees one and two can vary, giving at most V=p^(2k−3e) vector values, with the second aggregate trivial when 2e=k. Each combined modular signed vector lifts to at most 3^d ordinary signed coordinate vectors, since each coordinate is between −(Q−1) and 2(Q−1). Thus
```
(r−1)Σ_w s_w(s_w−1) ≤ 2·3^d W V.
```
If r≥2W, the left side is at least r³/(4W) by Cauchy and r≥2. Otherwise r<2W. Summing r≤2W+(8·3^d W² V)^(1/3) over pᵉ classes gives
```
n ≤ 2W pᵉ + (8·3^d)^(1/3) Q^(2/3).
```
For the dominating P, W pᵉ≤W√P=Q/√P≤Q^(2/3). This finishes the uniform bound. No implicit constant depends on the prime factorization or on the degrees.

## Prime squares and cubes give sharp standard-moment examples

Take p>3 and coordinate functions t,t²,t³. Equality of three vector sums modulo pᵏ is equivalent to equality of the two monic root polynomials modulo pᵏ by Newton's identities. Factors formed by parameters in different residue classes a modulo p separate uniquely. To justify this elementary form of Hensel uniqueness, work one digit at a time: if two products of monic factors agree and corresponding factors agree mod pʲ, then after dividing their differences by pʲ the equality of products modulo pʲ⁺¹ becomes a sum of corrections times the other factors mod p. Reducing modulo each monic factor (X−a)^m leaves its correction times a unit; the correction has smaller degree so it is zero. Start at j=1 and induct.

For Q=p² choose t=a+p b, where 0≤a<p and b belongs to an ordinary additive B₃ subset of ℤ/p of size Ω(p^(1/3)). Such subsets follow, for example, by taking a Bose–Chowla modular row for a nearby cube-size modulus, representing it in an interval of length <p/3; then ordinary uniqueness persists after reduction mod p. For fixed a, equality of the group factors fixes Σb mod p, so the B₃ property of b recovers its multiset even when fewer than three entries have residue a (pad to three). Hence the chosen t form a genuine modular B₃ moment row of size Ω(p^(4/3))=Ω(Q^(2/3)).

For Q=p³ take
```
t=a+p b+p²[b³]_p,       0≤a<p,   0≤b<p/3.
```
Within one fixed-residue factor, writing y=b+p[b³]_p, its coefficients after shifting X by a give Σy modulo p² and the second elementary symmetric function of the y's modulo p (or zero when fewer than two entries occur). Consequently Σb mod p and Σb² mod p are determined. The first residue recovers the *integer* Σb because at most three b's occur and each is smaller than p/3. Subtract that known sum from Σy modulo p² and divide by p to recover Σb³ modulo p. The first three field power sums identify all the b's with multiplicity; for shorter multisets use their known length. The t's form a true modular B₃ moment row of size Ω(p²)=Ω(Q^(2/3)). Both modular examples give ordinary integer examples by flattening the three least residues with radix 3Q+1.

## Balanced squarefree examples

Over finite F_s consider the one-dimensional subspaces (points) of a four-dimensional symplectic vector space and the two-dimensional totally isotropic subspaces (lines). Each side of the incidence graph has L=(s+1)(s²+1) vertices. Each point belongs to s+1 lines, the one-dimensional subspaces of its two-dimensional orthogonal quotient. Every line has s+1 points, giving the same number of lines by counting incidences. Two distinct points span a unique projective line, ruling out a 4-cycle. A 6-cycle would give three distinct points pairwise orthogonal but on three different lines. Their span is totally isotropic and has dimension at most two by nondegeneracy, so they are on one line. The graph has L(s+1) edges and girth at least eight.

Pick two distinct primes P,R between L and 4L by Bertrand's postulate, above 3. Label the two graph sides by different residues modulo P and R, respectively. Let Q=P R and take one CRT parameter for each incidence edge. In the three standard moments, equality of triple sums determines the endpoint multisets on each side by Newton at that prime. Cancelling repeated edges in two distinct equal triples would leave a balanced alternating multigraph of at most six edges. Any nonempty such multigraph has an alternating cycle; tracing it in the bipartite graph gives a simple cycle of length at most six (or an edge appearing on both sides, already cancelled). Girth eight excludes this. Thus the chart is modular B₃ on L(s+1)=Θ(Q^(2/3)) parameters even though P⁺(Q)=Θ(√Q). Again a carry-free flattening gives the ordinary example.

The finite Bose–Chowla input used above is Theorem 1 of Nathanson, [The Bose–Chowla argument for Sidon sets](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf). The cube and balanced squarefree examples give independent sharpness proofs without this input.
