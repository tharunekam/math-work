# One cubic-span B₃ row forces a cubic universal donor slope

There are absolute constants c,η>0 and arbitrarily large m for which a single m-site integer B₃ row A has diameter O(m³) and the following property. For **every real slope** 1≤λ≤c m³, there is a finite B₃ donor B such that no integer translate of its rounded image floor(λB) adjoined as genuinely new sites to A gives a B₃ union. The same assertion holds after deleting any ηm sites of A. The donor can be normalized to contain zero. This is a universal-donor lower bound; the choice of donor may depend on λ.

The cubic order is sharp. For a seed in [0,T] choose C=3T+4 and an integer dilation exceeding 3C+3T. In every equal three-sum, reduction modulo the dilation recovers the number of donor sites and the sum of the seed sites. The seed and donor B₃ properties then recover both multisets. Thus every cubic-span seed admits a universal unthinned graft at O(m³) slope.

## Projective cubic-sum chart

Take q=5^(4k+1), and in the degree-four extension choose τ of degree four whose four ordered conjugates have nonharmonic cross-ratios. One fixed choice is a root of X⁴+X²+2X+2 over F5. In the quotient by that polynomial X has multiplicative order 624, which also proves it is a field. Since the ground extension degree is 1 mod 4 the four conjugates over Fq are the same four in the same order. For T_i=τ^(5^i), one cross-ratio (T₀−T₁)(T₂−T₃)/((T₀−T₃)(T₂−T₁)) is 3+τ+3τ²+4τ³. It does not belong to F5, and neither does any anharmonic transform of it. In particular the cross-ratio in any ordering differs from 0,1,−1. The accompanying exact checker verifies the field operations.

Fix a generator g of F_(q⁴)^*. Set v=(q⁴−1)/(q−1). Take projective logarithms modulo v of all q+1 points of the line of nonzero homogeneous linear forms evaluated at τ, modulo scaling: these are 1 and τ+a, a∈Fq. The set is cyclic B₃: equal signed products of three forms up to a ground scalar give equal polynomials up to a scalar, since their difference has degree at most three at τ. Thus their multisets agree, including the factors representing infinity.

We view a projective multiplier u∈F_(q⁴)^*/Fq^* in the three-dimensional algebraic torus of projective four-tuples with every coordinate nonzero. A representative embeds as (u₀,u₁,u₂,u₃)=(u,u^q,u^(q²),u^(q³)); changing it by a ground scalar preserves its projective class. Define S as the hypersurface on which the cross-ratio equation for these four coordinates is that of the four conjugates of τ, with denominators cleared. On the cyclic group under consideration its members are precisely the identity and the singleton ratios of projective chart sites. Indeed if all coordinates are distinct, the unique Möbius map matching three conjugates also matches the fourth. Conjugating by Frobenius and using uniqueness shows it is defined over Fq. Its numerator and denominator therefore represent chart points. If only two coordinates are distinct they alternate as a,b,a,b, and the cleared equation fails since the prescribed cross-ratio differs from 0,1,∞. The four equal coordinates give the identity.

## Which multipliers can lose the split-quadratic witnesses?

Write V=span(1,τ,τ²) inside the degree-four extension. For nonidentity u, both V and uV have dimension three, and their intersection has dimension two. To see the upper bound, a stabilizing representative must satisfy u,uτ,uτ²∈V, which successively rules out coefficients of degree two and one in u. The projective intersection is a pencil of pairs of homogeneous quadratics P,Q with P(τ)=uQ(τ), where a common scalar is immaterial. On each pencil the discriminant is a binary quadratic. It cannot vanish identically since the nonsingular conic of squares contains no line in odd characteristic. If the pencil is tangent, every member contains one common linear factor L: a rational tangent to the square conic meets it at a rational form L² and consists exactly of the forms divisible by L. If the P-pencil has that property, u⁻¹L(τ) and τ u⁻¹L(τ) both belong to V, hence the former has degree at most one. This makes u a singleton ratio. The Q case is identical. The same argument shows each ground-field site can appear in at most one P and one Q for nonsingleton u. No split P and Q can share a factor unless u is a singleton ratio.

Outside S the two discriminants therefore have two distinct projective roots each. If they are not proportional, the quadratic-character Weil bound gives ≥q/4−O(√q) pencil members on which each is a nonzero square. In an affine parameter the individual discriminants and their product each have a simple root somewhere over the algebraic closure, after accounting for a possible root at infinity. In particular none is a scalar times a square. Apply the bound to (1+χ(E))(1+χ(F))/4 and discard the bounded number of zeros. Each successful pair yields a proper difference on four distinct sites; maximum vertex degree is two. See [Theorem 3.7 for the Weil estimate](https://people.cs.uchicago.edu/~laci/papers/span1.pdf).

If the discriminants are proportional there are two distinct common branch parameters. At each, both forms are squares over the algebraic closure, giving a projective four-tuple of square roots r_i of u_i which is a Möbius transform of T_i. To justify cancellation over the split extension algebra, a denominator linear form vanishing at one T_i would force the numerator to vanish there too. Proportional linear forms would then give three equal other u_j, making u scalar. Thus both square-root tuples are nonzero in every coordinate and have four distinct coordinates. The two tuples differ, after an overall scaling, by sign flips. One flip cannot preserve the cross-ratio, as the other three coordinates would determine the identity Möbius transformation. No flips would give the same rational function and the same branch parameter. Up to overall sign, exactly two coordinates flip.

Suppose two flipped coordinates are a,b, with other coordinates c,d. Equality of cross-ratios implies
```
((a+c)(a−d))/((a+d)(a−c)) = ((b+c)(b−d))/((b+d)(b−c)).
```
All denominators are nonzero by distinctness in both tuples. Expanding gives (a−b)(ab+cd)=0, hence ab=−cd. Reorder the four T_i in accordance with this partition, and rescale the root tuple as (a,b,1/a,−1/b). Put A=a², B=b². The corresponding cross-ratio of the reordered T_i equals
```
λ₀=(a−b)(1/a+1/b)/((a+1/b)(1/a−b))=(A−B)/(1−AB).
```
Here λ₀ is a field cross-ratio, unrelated to the real graft slope. It follows that every bad nonsingleton lies on a member of a bounded family C of projective curves. Each is the image, up to permutation, of
```
[A,B,1/A,1/B],       B=(A−λ₀)/(1−λ₀ A)
```
in the projective torus. Allow both overall normalizations and all permutations; at most s=48 curves suffice. Equivalently the union for a given ordering is cut out on the torus by
```
x₀x₂=x₁x₃,
λ₀²(x₀x₂−x₀x₁)²=x₀x₂(x₀−x₁)².
```
Indeed normalize x₀x₂=x₁x₃=1, leaving a simultaneous sign choice, and factor. If AB=1 the factored equation forces A=B=±1, and both points already lie on the Möbius graph. If 1−λ₀A=0 then A−λ₀ is nonzero because λ₀²≠1, so no curve point is lost in passing to the graph. These equations therefore introduce no extra torus components.

## Uniform escape from the bad curves

Each curve is irreducible of projective degree at most four: after writing B=N(A)/D(A) clear denominators to obtain [A²ND,AN²,ND,AD²]. Its stabilizer among projective diagonal scalings has at most two elements. Any such scaling preserves x₀x₂=x₁x₃, since that equation holds at any point of the curve. Lift the scaling to the normalization as (A,B)↦(aA,bB). It must map the displayed Möbius graph into one of at most two lifted graphs. For each target graph the ratio of its unique zero to the original zero determines a. The two Möbius graphs have finite, nonzero, distinct zeros and poles since λ₀≠0,±1. Comparing their nonzero rational functions now determines b. This also gives at most two group elements translating one specified curve onto another.

Let a cyclic subgroup G of order t be contained in S∪C and put E=G∩C. No nonidentity singleton ratio and its square can both be nonidentity singleton ratios. In additive notation differences a−b=g, c−d=2g would give 2a+d=2b+c, contrary to cyclic B₃. Squaring has fibres of size at most two in G, and at most two elements square to the identity. Hence |E|≥(t−2)/3. On the other hand,
```
|E|² = sum over h∈G of |E ∩ hE| ≤ (2s²)t + (16s²)t.
```
There are at most 2s² translates with a shared curve component. In each other translate every pair of distinct projective curves meets in at most 4·4 points by Bézout. Thus t<10⁶, with room to spare for s≤48.

There is a uniform M=10⁷ such that some one of the first M positive powers of any element of order greater than M lies outside S∪C. For every ordering choose either of its two defining polynomials above and multiply these choices by the homogeneous cross-ratio equation defining S. Use all products from the 24 possible orderings. Their simultaneous zeros on the torus are exactly S∪C. Each product has degree ≤2+4·24=98 and contains at most binom(102,4)<10⁷ monomials. At the powers of a fixed tuple, each product evaluates to a sum of at most M exponentials b_j α_j^k over the algebraic closure. Combine equal nonzero bases. If the first M positive evaluations vanish, the Vandermonde determinant forces all coefficients zero. Every power would then belong to S∪C, contradicting the subgroup bound. In particular for every integer 1≤d≤v/(M+1), the class of g^d has order at least v/d>M and some jd, 1≤j≤M, is generic.

## Physical differences and arbitrary real slopes

Independently retain or add v to each least projective logarithm, as an ordinary integer. All lifts are B₃ by reduction mod v and lie in [0,2v). For every generic 1≤e<v, select ≥q/40 pairwise disjoint distinct-site witnesses from the pencil for all sufficiently large q. Each unlifted difference equals e modulo v and lies strictly between −2v and 2v. Adding v to individual sites can adjust it to e with probability at least 1/16. Independence on the matching, a Chernoff bound and a union bound over v values produce a single lift with at least q/2000 disjoint witnesses for each such e. Delete up to q/5000 sites arbitrarily; every generic discrepancy still occurs. Translate the resulting row to start at zero if desired.

For 1≤λ≤v/(10M²), Dirichlet's pigeonhole principle supplies 1≤b≤2M with distance from bλ to an integer s at most 1/(2M). Then 1≤s≤v/(M+1) for all sufficiently large q. Pick j≤M with e=js generic, e<v. Since |jbλ−e|≤1/2, the integer e is a floor or ceiling of jbλ. A pair of donor sites t,t+jb can therefore be placed so that their rounded images have exact difference e. For rational λ the fractional parts attain all residues of its denominator and for irrational λ they are dense; in both cases t may be arbitrarily large. The optional donor {0,t,t+jb} is B₃ for t>3jb by separating the number of high sites. A representation e=a+b'−c−d on the retained seed turns the proposed pair into a triple collision at every translation for which the donor sites are new. This gives the claimed single-seed cubic lower bound and its deletion stability.

This result is a necessary cost of a graft that must work on every donor. It supplies neither a full interval of four-term differences on this one seed nor a resolution of the unrestricted infinite problem.
