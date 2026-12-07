# Classifying maps and embeddings between full moment charts

Let E=F_(p^r), K=F_(p^n), h,s≥2, and p>2s. Regard E,K inside a common algebraic closure. Suppose a map Γ_s(E)→Γ_h(K), written γ_s(u)↦γ_h(T(u)), extends to an affine F_p-linear map E^s→K^h. Apart from the constant maps, these are exactly

    r divides n,      T(u)=c+P(u^(p^i)),
    c∈K, P∈K[X], P(0)=0, 1≤deg P≤⌊s/h⌋, 0≤i<r.

There exists an injective affine F_p-linear embedding of the entire source ambient space carrying its moment chart into the target chart exactly when

    r | n,        h | s,        n/r ≥ s/h.

For sufficiently large |E| in terms of s the same criterion characterizes **point-set Freiman-(s+1) embeddings**, where both preservation and reflection of length-(s+1) equalities are required, without presupposing a linear extension. For a one-way Freiman-(s+1) homomorphism the complete nonconstant classification is the polynomial list above, without the h∣s or full-rank condition. In particular the full equal-order Freiman-(h+1) automorphisms of Γ_h(F_(p^r)) are exactly u↦a u^(p^i)+b, with a≠0 and 0≤i<r, in this characteristic and large-field range.

## Why only one Frobenius coordinate survives

Over the algebraic closure any F_p-linear function of a variable u∈E is a linearized polynomial Σ_(i=0)^(r−1)a_i u^(p^i). Therefore the first coordinate of the affine extension has a unique reduced polynomial form T(u)=c+Σ_i P_i(u^(p^i)), with P_i(0)=0 and degrees ≤s. The same separated form must hold for T(u)² because h≥2. If two P_i are nonzero, their product contributes a nonzero two-digit monomial to T²; each such coefficient is twice the product of its two individual coefficients. No other pair can cancel it by uniqueness of base-p digits. Pure squares cannot supply a mixed term since 2s<p. All these monomials have degree less than p^r and thus represent distinct functions, including when both indices are near r−1. It follows that at most one P_i is nonzero.

Since T takes values in K, raising T to p^n must fix it. On functions of E this sends its unique occupied digit position from i to i+n mod r. A nonconstant term of degree ≤s<p cannot coincide with a term at another position. Hence r∣n, which identifies E as a subfield of K. Uniqueness of coefficients then puts c and the remaining polynomial P_i in K.

If b=deg P_i and h b>s, let j≤h be the first index with jb>s. Then jb≤s+b≤2s<p. The j-th coordinate T^j has a nonzero pure digit of degree jb>s at position i, impossible for an affine function of the source moments of orders 1,…,s. This proves the upper degree bound. Conversely the powers up through h of each polynomial on the displayed list use only source moments of orders ≤s and one fixed Frobenius automorphism, so they do extend affinely.

The source moment chart affinely spans all of E^s: any F_p-linear functional vanishing there is zero because all exponents j p^i (1≤j≤s, 0≤i<r) are distinct below |E|. If h does not divide s, the j=s input coordinate is invisible to every output as h deg P_i<s, so no such extension can be injective. In the divisible case write s=dh. An injective extension requires n/r≥d by dimension. For sufficiency take α of degree n/r over E and T(u)=Σ_(k=1)^d α^(k−1)u^k. The top d coefficients in successive powers of T are scalar multiples of d consecutive powers of α, independent over E even when n/r>d. The block proof in [the folding construction](FoldedMomentSubcharts.md) gives the linear injection.

## Recovering ambient injectivity from equality reflection

If |E|>64((s+1)!)², the [integral presentation theorem](UniformMomentFreimanGroup.md) supplies the affine extension to every one-way (s+1)-homomorphism into an abelian group. To recover injectivity assume also |E|>(s−1)^(2s+2). Every vector v∈E^s occurs as the difference of two sums of s+1 curve points: by additive character orthogonality, the number of ordered realizations has main term |E|^(s+2) and error in absolute value at most (s−1)^(2s+2)|E|^(s+1), uniformly in v, by the polynomial Weil bound. A nonzero vector in the kernel of the linear part would produce equal target sums with different source sums, contrary to reflection. Conversely an injective ambient extension preserves and reflects every equality of equally long sums. This proves the point-set classification with explicit sufficient size bounds.
