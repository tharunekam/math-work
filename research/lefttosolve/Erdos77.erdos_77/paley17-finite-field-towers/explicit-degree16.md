# An explicit degree-sixteen field realizing fitting rank twelve

Let A be the specified zero-one adjacency of the 17-vertex Paley graph, and put ρ(K)=min_d rank(A+diag d) over a field K. There is an explicit number field E of degree exactly 16 and an explicit seventeen-entry diagonal with ρ(E)=12. The full tower ℚ ⊂ E ⊂ E(√17) has fitting ranks 13, 12 and 9, and degrees 1, 16 and 32 over ℚ. The prime 139 has a degree-one place in E and stays nonsplit in ℚ(√17). In particular ρ(F₁₃₉)=ρ(ℚ₁₃₉)=12, and the simultaneous prime-field and p-adic conclusion holds on a set of lower density at least 1/32.

## The field and the entries

Write t²=−17. In K=ℚ(t) put
$$\delta=\frac{-30033152-3031406t}{5148825}
       =-33\left(\frac{5593+271t}{13035}\right)^2.$$
Set w²=δ. Then B=ℚ(t,w)=ℚ(√−17,√−33) is biquadratic. The two imaginary quadratic fields are distinct since 33/17 is not a rational square. Alternatively, the degree-one place t=3 mod 13 has δ=5 mod 13, a quadratic nonsquare.

The [coefficient table](explicit-degree16-coefficients.json) uses a triple [a,b,c] for (a+bt)/c and a pair of triples [P,Q] for P+Qw. The monic quartic is
$$ f(Z)=Z^4+c_3 Z^3+c_2 Z^2+c_1 Z+c_0,$$
with cᵢ given by the entry polyᵢ. Set E=B[z]/f(z). The coefficients are integral at the degree-one place above 7 specified by t=2 and w=2. Both square roots are simple modulo 7. There f reduces to Z⁴+Z³+3Z²+6Z+5. Modulo this polynomial Z^(7⁴)=Z, and gcd(Z^(7²)−Z,f)=1 in F₇[Z]. Thus the reduction is irreducible. Monic factorization over B would give a monic factorization at this discrete valuation ring and hence in the residue field. This proves [E:B]=4 and [E:ℚ]=16. [Exact Frobenius and gcd calculation](explicit-degree16-receipt.json).

Let S(Z) and T(Z) be the degree-at-most-three polynomials whose coefficients in ascending order are the table's shift₀,…,shift₃ and cross₀,…,cross₃. Start x₀=z and set xⱼ₊₁=S(xⱼ) for 0≤j<4. Exact reduction in E gives x₄=x₀, and x₀,…,x₃ are four distinct roots of f. Sending z to S(z) therefore gives a cyclic quartic extension E/B. Put yⱼ=T(xⱼ).

On the pairs of opposite vertices modulo 17, assign x₀,…,x₃ to the paired representatives 1,2,4,8, and y₀,…,y₃ to 3,6,5,7. Assign (−4+4t)/9 to vertex zero. These assignments specify every diagonal entry of the ordinary matrix A+diag d.

## Exact rank over E

Reflection i↦−i commutes with the matrix. The even and odd subspaces have dimensions nine and eight. Use representatives (2,4,5,3,7,8,1,6,0), omitting zero from the odd sector. Between nonzero representatives the entry in either sector is Aᵢⱼ ± Aᵢ,₋ⱼ + dᵢ[i=j]. In the even sector the additional column has entries Aᵢ₀, the additional row has entries 2A₀ⱼ, and d₀ occupies their intersection. Take the leading six representatives as a pivot in each block. Exact rational reduction in the basis tⁱwʲzˡ (0≤i,j≤1, 0≤l≤3) verifies both 6×6 pivot determinants are nonzero. It verifies all nine seven-by-seven bordered determinants of the even block and all four bordered determinants of the odd block are exactly zero. The two Schur complements vanish, proving the matrix has rank 6+6=12. The verifier computes determinants by column-subset expansion. Every rational number is represented by a reduced signed numerator and positive denominator. [Exact algebra verifier](verify-explicit-degree16.js).

The field omits √17. Indeed, at 139 the tower has the successive simple roots t=20, w=6, z=0. The quartic reduces to Z⁴+30Z³+3Z²+Z and its derivative at zero is one. Successive Hensel lifting embeds E in ℚ₁₃₉. Since 17 is a nonsquare mod 139, it is a nonsquare in that local field. Over every characteristic-zero field, the previously established near-spectral classification forces a root of X²−X−4 whenever the fitting rank is at most eleven. The root exists exactly when √17 belongs to the field. This proves ρ(E)=12. Adjoining √17 gives minimum nine and doubles the degree. The previously established rational minimum is thirteen. [Near-spectral classification](https://github.com/tharunekam/math-work/pull/525) · [Rational lower and upper bounds](https://github.com/tharunekam/math-work/pull/520).

## Finite fields, local fields and splitting density

All denominators in the displayed presentation are units at 139. The reduced diagonal in vertex order 0,…,16 is
$$(132,0,34,6,10,134,37,115,65,65,115,37,134,10,6,34,0).$$
Its leading twelve-by-twelve minor is invertible in F₁₃₉, and the [Lean candidate](RamseyPaley139.lean) stores a twelve-column factorization and a right inverse of that minor. The [universal finite-characteristic classification](https://github.com/tharunekam/math-work/pull/535) supplies the global lower bound twelve in F₁₃₉, since its nonsquare 17 excludes both spectral roots. Thus the two minima over F₁₃₉ and ℚ₁₃₉ are attained by the certified reductions and embeddings. More generally, over every finite extension of either field the minimum is twelve for odd residue degree and nine for even residue degree. In the finite-field case residue degree means the field extension degree over F₁₃₉. In the local case ramification is arbitrary and the spectral square root exists exactly in even residue degree.

The same verifier checks all good primes ≤2,000 for which t,w,z have successive simple roots already in the prime field and 17 is a nonsquare. It directly reproduces rank twelve over the primes 139, 607, 787, 811, 1571, 1723 and 1999. This finite list concerns the given integral presentation and primes avoiding its denominators, 2 and 17. It supplies no completeness claim for other presentations.

Let N be the Galois closure over ℚ of E(√17). In Gal(N/ℚ) the stabilizer of an embedding of E has half its elements acting nontrivially on √17. Counting fixed embeddings across that coset gives |Gal(N/ℚ)|/2 incidences. An individual group element fixes at most sixteen embeddings, so a conjugacy-stable subset of size at least |Gal(N/ℚ)|/32 has a fixed embedding and acts nontrivially on √17. Chebotarev gives the lower density 1/32. Outside the finitely many bad reduction primes each such Frobenius gives an embedding E→ℚₚ, an ordinary reduction and the same pair of exact minima. [Fixed-embedding argument and references](reflection-degree.md).

The coefficients were recovered from the ramified 11-adic chart by lattice reduction, using elementary symmetric functions on the two four-element orbits and interpolation between them. The proof uses only the exact identities, irreducibility tests and the source-pinned lower bounds. Its individual components can be checked without reproducing the 11-adic search. The symbolic and number-field computations are executable certificates. Separate stock Lean checks cover the named finite residue declarations.
