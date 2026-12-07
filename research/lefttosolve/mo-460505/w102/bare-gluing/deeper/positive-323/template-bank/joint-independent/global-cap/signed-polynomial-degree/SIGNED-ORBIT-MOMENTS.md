# Polynomial moments of a ternary signed line orbit

Let V be an n-dimensional vector space over F₃, with n at least 2. The signed defect map F takes value zero on the short axes and at the origin. A long signed line family with base difference d and signed value t contributes the six input vectors in the two affine lines d+⟨t⟩ and −d+⟨t⟩. They are disjoint because d and t are linearly independent. Every input in either line has the same value t. The arguments below only require this decomposition. For the exact single-fibre statements we also require that one long signed value occurs in exactly one such family. In the regular model considered on W102, the distinct-projective-hole classification supplies this last condition. See the explicit local template census at commit 27522cbf7d0a2620363282caf70daaa10366e8c8.

## One fibre

For linear forms u,v on V set p=u(d), q=v(d), a=u(t), b=v(t). Summing (p+ka)(q+kb) for k in F₃ cancels the constant and linear terms and leaves 2ab. The line at −d contributes another 2ab. Consequently

    Σ_{x in ±d+⟨t⟩} u(x)v(x) = u(t)v(t).

The six linear terms sum to zero. The accompanying core Lean module formalizes both six-term identities in F₃ and their weighted sum over an arbitrary finite list of orbit records. This computation uses the same signed value on both lines.

## The top two possible polynomial degrees

Every scalar function on F₃ⁿ has a unique reduced polynomial, with each exponent 0, 1 or 2. This follows by interpolation in each coordinate. In particular, reduced degree is invariant under invertible linear coordinate changes. Linear substitution preserves the upper degree bound, reduction by x³=x can only lower it, and the inverse change gives the opposite inequality.

For a scalar function h on the outputs, define f(x)=h(F(x))−h(0). On a long orbit f has constant value w(t)=h(t)−h(0), and it vanishes on the zero fibre. The total of f in F₃ is zero because each long orbit contains six vectors. The reduced monomial X₁²⋯Xₙ² is the only one with nonzero sum on the entire vector space. Its sum is (−1)ⁿ. Thus f has zero coefficient on that monomial. Since f(−x)=f(x), all odd-degree monomials have zero coefficient by uniqueness of reduction. This gives degree at most 2n−2, also for h(F) itself.

For a complete test at degree 2n−2, form the symmetric matrix over F₃

    M_h = Σ_{signed long families (d,t)} w(t) · t tᵀ.

By the six-point identity, its (i,j) entry is Σₓ xᵢ xⱼ f(x). If i and j differ, every other coordinate exponent has to equal 2 and these two exponents must both be 1 in any contributing monomial. The entry is therefore (−1)ⁿ times the coefficient on that particular degree-2n−2 term. A diagonal entry similarly gives (−1)ⁿ times the coefficient of the term missing Xᵢ², since the degree-2n coefficient is already zero. These cases exhaust the monomials of degree 2n−2. It follows that

* M_h nonzero is equivalent to reduced degree exactly 2n−2.
* M_h zero implies reduced degree at most 2n−4.

For n=7 and a linear output functional L, this says the scalar component L(F) has degree exactly 12 precisely when Σ_t L(t) t tᵀ is nonzero. The degree-five lower obstruction from the 216 protected observations puts each nonzero scalar component of a completion of specimen 323 in the set of degrees {6,8,10,12}. The 327 complete signed values of a hypothetical extension are not all determined by the specimen. The matrix test does not assume a cancellation or a noncancellation for them.

## Exact fibre indicators and vector host restrictions

If the signed value t≠0 occurs in one long family, choose h to be its indicator on output space. The matrix is t tᵀ and has rank one, so its six-point fibre has an indicator of exact reduced degree 2n−2. There is also a direct polynomial. In coordinates with t along the last basis vector, write d' for the first n−1 coordinates of d. The six-point set has indicator

    Π_{i=1}^{n−1} (1−(Xᵢ−d'ᵢ)²) + Π_{i=1}^{n−1} (1−(Xᵢ+d'ᵢ)²).

The degree-2n−2 coefficient of X₁²⋯Xₙ₋₁² is twice (−1)ⁿ⁻¹ and is nonzero.

In a three-dimensional vector host with three signed values t₁,t₂,t₃ on its three diagonal projective axes, the three vectors form a basis. In that basis the matrix for a linear output component L is diagonal with diagonal entries L(t₁),L(t₂),L(t₃). Every component nonzero on this host has exact reduced degree four on the host. Across the 26 nonzero functionals, the ranks one, two and three occur with multiplicities six, twelve and eight. This last conclusion uses independence of the three diagonal directions, in addition to their distinctness. In complete quadrangle coordinates, the four shorts can be normalized to the projective all-nonzero sign vectors; their three diagonal points are the three coordinate axes.

For any linear form a, the hyperplane indicator 1−a(x)² also yields

    Σ_{x in ker a} f(x) = − Σ_{signed long families (d,t)} w(t) a(t)².

All sums and matrix identities here are in F₃. The results concern the algebraic description of a regular signed model and place no existence claim on an ambient geometry.

## Protected 36-orbit computation

For the zero-filled partial map of specimen 323, the seven-by-28 matrix has rank seven. Its ranks on the 1,093 projective output functionals are four for five functionals, five for 59, six for 342 and seven for 687. All nonzero components of this zero-filled map therefore have degree 12. A component of degree at most ten in a full completion requires the remaining 291 families to cancel its nonzero protected moment. The directly computed rank counts occur at 884bf58e15885d500574cb76bf99423c686a4aa4. An independent interpolation of all 2,187 input vectors gave the same high coefficients, with the entire 15,309-byte ternary coefficient array having SHA-256 f5c5f815db11486a59871b1ffc55dc091ae5ab6bffd328e6ac2b51c9a7a9b0af. The executable verifier is 0847ff561081f800b165903daf3ed4cb3667ae34.
