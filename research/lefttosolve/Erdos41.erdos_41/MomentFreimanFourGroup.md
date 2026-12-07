# The universal integral Freiman-four group of the cubic moment curve

Let K=F_{p^n}, p>3, and γ(x)=(x,x²,x³). Take the free abelian group on symbols e_x for x∈K, and impose the relations

    e_a+e_b+e_c+e_d=e_u+e_v+e_s+e_t

whenever the corresponding two four-term moment sums in K³ agree. Repeated entries are allowed. The canonical map e_x↦(1,γ(x)) gives an isomorphism of the resulting group with

    ℤ ⊕ (K,+)³.

Consequently every Freiman-four map from the full curve to an abelian group H has exactly the form c+L(γ(x)) with L:(K,+)³→H additive. In particular all such maps to torsion-free groups are constant. Even imposing only two explicitly described affine orbits of four-term relations gives the same presentation. On a prime field one orbit suffices.

## A circle relation detecting mixed Frobenius exponents

Let q=p^n. For q≥7, choose a generator (a,b) of the unit circle a²+b²=1 using the rotation multiplication. If −1 is a square this circle is isomorphic to K* via a+ib. Otherwise it is the norm-one subgroup of the quadratic extension. It has order q−χ(−1)>4. A generator is off the four axes. It also cannot lie in a proper subfield in both coordinates: a subfield of size s≤√q contains at most s+1 unit-circle points, strictly fewer than the order of this generator. The fixed template is the curve relation between the four-element multisets

    {1,−1,0,0}   and   {a,−a,b,−b}.

Their first and third moments vanish, and their second moments equal two. The fourth moments differ because 1−a⁴−b⁴=2a²b²≠0. If q=5 instead use the four nonzero field elements versus four zeros. Their first three moments agree and their fourth moments differ.

For 0<j<n put σ=p^j. The circle template also disproves preservation of the power function x^{1+σ}. Indeed its two sums for that function are 2 and 2(aa^σ+bb^σ). If the latter equals two then the unit vectors (a,b),(a^σ,b^σ) have dot product one. Their difference is orthogonal to (a,b), hence a scalar multiple of (−b,a). Its squared norm is zero, whereas (−b,a) has squared norm one. The scalar is zero and therefore both a,b lie in the fixed field of σ, a contradiction. Raising the two unequal values to any Frobenius power maintains the inequality.

## All field-valued functions preserving the orbit

Let V be the K-linear space of K-valued functions on K preserving every affine translate/dilate of the fixed template. It contains the constants and is invariant under x↦ux+v for u≠0. Every function has a unique polynomial of degree at most q−1. Averaging f(ux) with multiplicative character weight u^{-d} over u∈K* extracts its degree-d monomial. The degrees 0 and q−1 share the trivial character; subtract the known constant term to separate them. Thus V is a monomial space. Applying the same projection to (x+1)^d shows that any monomial degree k with base-p digits bounded by those of an admitted d is also admitted: the binomial coefficient is nonzero, as follows by multiplying the factors (1+x^{p^i})^{d_i}. [Background on monomial extraction and p-shadows in affine-invariant codes](https://people.csail.mit.edu/madhu/papers/2012/lifts-v2-eccc.pdf#page=9)

If some digit of d is at least four, its shadow contains 4p^i. This monomial fails the fixed template because x⁴ does. If d has two nonzero digits, the shadow contains p^i+p^j, i<j. This fails by the mixed Frobenius calculation. The only remaining degrees are zero and p^i,2p^i,3p^i for 0≤i<n. All these 1+3n distinct monomials are indeed admitted, since the original moment equations remain valid after Frobenius. We have computed V exactly. The same answer holds when every four-term relation of the curve is imposed.

## The integral augmentation group

Affine parameter changes induce affine maps of the cubic moments, so all translated templates are genuine four-term relations. Besides the global template, take the prime-field version (using the explicit five-element formula when p=5) and all its parameter-affine images inside K. Its signed multiplicity vector ρ has sum zero and at least one coefficient ρ_s equal to 1 or −1. On any affine F_p-line L, sum its images under the p−1 affine parameterizations taking s to a chosen x∈L. Each other template site ranges once over L excluding x. The resulting relation is

    ρ_s (p e_x − Σ_{y∈L} e_y)=0.

Subtracting two such relations on the line through x,x′ shows p(e_x−e_x′)=0. Therefore already for the group presented by just the two orbits, the augmentation kernel T is an elementary abelian p-group. Splitting off e_0 gives ℤ⊕T. The K-linear space of homomorphisms from this group to additive K has dimension 1+dim_{F_p} T. By the preceding monomial calculation that dimension is 1+3n: the extra prime-line relations preserve all admitted monomials. Hence |T|=p^{3n}.

Finally the canonical map from T to K³ is onto. For any x, the three vectors γ(tx) for t=1,2,3 separately span (x,0,0),(0,x²,0),(0,0,x³) over F_p by the invertible Vandermonde system. Squares span additive K by (x+1)²−(x−1)²=4x, and cubes do by (x+1)³+(x−1)³−2x³=6x. The surjection has source and target of the same finite size. The canonical map is consequently an isomorphism. Imposing any further genuine moment relations cannot change this image, proving all the assertions.

## Size of the four-sum error in any integer B₃ realization

For a real assignment f on K consider one nonzero template vector ρ of total sum zero. Average over all q(q−1) affine maps. Double transitivity gives the exact identity

    E_{u≠0,v} |Σ_x ρ_x f(ux+v)|² = (q/(q−1)) (Σ_x ρ_x²) Var_K(f).

The diagonal pairs average the squared entries; each ordered pair of distinct sites ranges uniformly over all distinct image pairs. Subtract the mean from f and use Σ_{x≠y}ρ_xρ_y=−Σ_xρ_x² to obtain the identity. It holds for every real assignment.

If f is injective with integer B₃ image, its variance is Ω(q⁶). Indeed the middle half of the sorted image lies in an interval of length L containing at least q/2−O(1) B₃ values. Its binomial number of distinct triple sums is at most 3L+1, hence L≳q³. Independent lower and upper quartile draws, each occurring with fixed positive probability, differ by at least this much. The identity Var(f)=E[(f(X)−f(Y))²]/2 gives the claim. Thus at least one affine image of that exact field four-sum is distorted by Ω(q³) in every integer B₃ realization. If the image span is at most Dq³, all errors are at most 4Dq³, so a positive D-dependent fraction of the template orbit is distorted by at least c q³. This gives an obstruction at the full cubic scale even when exact preservation is relaxed.

The [independent matrix replay](moment_freiman_four_rank.js) checks the affine-orbit relation ranks on nine fields through q=125, including F₂₅, F₄₉ and F₁₂₅, directly over the base characteristic and modulo 101. The [receipt](receipts/moment-freiman-four-rank.json) includes the actual templates and defining polynomials. In the three extension fields the ranks over the base characteristic are 18,42,115, and those modulo 101 are 24,48,124.
