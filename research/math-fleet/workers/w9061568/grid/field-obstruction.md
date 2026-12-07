# A rank-three incidence obstruction in characteristic two

For each d≥2, put m=4^d and K=𝔽₄(t). There is a configuration of n=2m points in the affine K-plane, no five collinear, with exact line counts

    t₂=m²,     t₃=0,     t₄=m(m−1)/6.

It satisfies the same pair partition and global Melchior inequality appearing in R22.H2, yet t₄/n²=(m−1)/(24m) tends to 1/24 and is at least 1/32. This shows that linear representability over an arbitrary field, the line-size bound, and the two global scalar constraints do not imply H2. The field is essential.

## Construction

First work in K^(d+1). Use the two slices 𝔽₄^d×{0} and 𝔽₄^d×{1}. For a line through two distinct points of the same slice, a nonconstant coordinate lies in 𝔽₄. Writing the points on the ambient K-line as x+s(y−x), that coordinate belongs to 𝔽₄ precisely for s∈𝔽₄. Every such parameter gives a point of the slice. Thus every spanned line internal to a slice has exactly four points; unordered-pair counting gives m(m−1)/12 lines per slice. For a cross-slice pair, the same line parameter is its last coordinate when based at the zero slice. The only allowed values at that coordinate are zero and one. Therefore each cross pair gives a distinct ordinary line. These cases account for all spanned lines.

A concrete linear map realizes exactly these incidences in K², replacing the generic-projection argument. Write D=d+1 and index coordinates from zero. Define

    L(x) = (∑ᵢ xᵢtⁱ, ∑ᵢ xᵢt^(Di)).

Distinct points differ in the first component because a nonzero polynomial over 𝔽₄ cannot vanish at the indeterminate t. For differences v,w with coefficients in 𝔽₄, the coefficient at degree j+Dk of det(L(v),L(w)) is vⱼwₖ−wⱼvₖ. All these degrees are distinct. Thus the determinant vanishes exactly when every two-by-two minor of v,w vanishes. This equivalence preserves every collinear and every noncollinear triple, hence exactly preserves the spanned lines and their multiplicities. The union contains a noncollinear triple, so its affine point configuration represents a rank-three matroid by homogeneous coordinates.

## Arithmetic and reality

Substitution in the pair identity gives 2m²+12t₄=(2m)(2m−1). The inequality m≥4 gives t₂≥3+t₄ and (2m)²≤32t₄. These three statements are formalized for natural numbers in FourLineSpectrum.lean with hypothesis 6t₄=m(m−1), which was proved by the slice count.

For d≥2 either individual slice has noncollinear triples and has no ordinary line spanned by its own points. Any real realization of the entire incidence structure, including all dependencies and independencies, would restrict to a noncollinear finite real point set with no ordinary line. This contradicts the real Sylvester–Gallai theorem. In particular the configuration need not satisfy Melchior on all of its induced restrictions. The example isolates the insufficiency of the global inequality; it is not a counterexample to the real theorem. The same obstruction rules out a real projective realization, since one may choose an affine chart containing a finite projective point set.

## References

The construction uses the elementary line structure of finite affine space. For the real ordinary-line theorem see Kelly's proof as presented in the *Sylvester–Gallai theorem*, or Green and Tao, *On sets defining few ordinary lines*, https://arxiv.org/abs/1208.4714.
