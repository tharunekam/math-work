# A linear bound from reducing cyclotomic unit directions

Work in the CM-unit branch of [the direction theorem](cm_unit_directions.md) with the normalized endpoints 0,1 and root group of order M. Suppose M=m p^a with p prime, gcd(m,p)=1 and p>m. Either every site sees at least floor(n/2) distances, or n≤m+2. In particular the global conclusion holds for every n whenever m≤15, using the finite real theorem through seventeen. This includes arbitrary prime powers in the conductor such as M=6p^a with p≥7.

## A finite-field direction lemma

Let k be a field of characteristic zero or characteristic greater than m≥1. Suppose x₁,…,xₙ and y₁,…,yₙ are separately lists of distinct elements of k and (xᵢ−xⱼ)^m=(yᵢ−yⱼ)^m for every i,j. If n≥m+3, then yᵢ=αxᵢ+β for every i, with α^m=1.

Put Xᵢⱼ=xᵢ^j and Yᵢⱼ=yᵢ^j for 0≤j≤m. These evaluation matrices have full column rank by their Vandermonde minors. The matrix of (xᵢ−xⱼ)^m is X A Xᵀ, with A antidiagonal and antidiagonal entries signed binomial coefficients. They are nonzero by the characteristic hypothesis. Since Xᵀ is surjective as a linear map onto k^(m+1) and A is invertible, the image is precisely the column space of X. Equality with the corresponding matrix built from Y gives equality of the two column spaces. Thus Y=X T for an invertible square matrix T. Every corresponding maximal minor for ordered lists of row indices differs by the common factor det(T).

Take four distinct indices a,b,c,d and choose an ordered set J of m−1 further indices, possible by n≥m+3, allowing the empty set for m=1. Writing Vₓ(J,a,b) for the Vandermonde determinant in the given row order, compare

    Vₓ(J,a,b)Vₓ(J,c,d) / [Vₓ(J,a,c)Vₓ(J,b,d)]

with its y counterpart. The common factors det(T) cancel. On each side the Vandermonde factors involving J cancel, leaving

    [(x_b−x_a)(x_d−x_c)] / [(x_c−x_a)(x_d−x_b)]

and the identical expression in y. Thus the correspondence xᵢ↦yᵢ preserves all cross ratios. A fractional linear transformation is uniquely determined by the images of three distinct projective points: the cross ratio with those three fixed points is itself an injective fractional linear function of the fourth. Therefore yᵢ=(A xᵢ+B)/(C xᵢ+D) at every listed point, with AD−BC≠0 and all shown denominators nonzero.

For each pair i,j the original power condition now reads

    (C xᵢ+D)(C xⱼ+D)/(AD−BC) ∈ μ_m(k).

For two indices choose a third index, then divide the two products involving that third index. It follows all C xᵢ+D belong to one multiplicative coset of μ_m(k), which has at most m elements. Since n>m and xᵢ are distinct this forces C=0. The transformation is affine, and its slope has mth power one by any pair. This proves the lemma.

## Application to normalized differences

All normalized sites zᵢ, their conjugates, and every nonzero difference and its inverse are integral in the cyclotomic field Q(μ_M) by the unit and descent results. Reduce at any prime over p, putting xᵢ=red(zᵢ), yᵢ=red(conj(zᵢ)). This requires no invariance of the chosen prime under complex conjugation. Both lists have distinct entries because their differences are units. Their slopes (xᵢ−xⱼ)/(yᵢ−yⱼ) are the reductions of the doubled directions. The p-primary component of a root of unity reduces to one, so all these slopes have mth power one.

When n≥m+3, the lemma gives a common affine relation. Because the endpoints 0 and 1 occur in both coordinate lists at the same indices, it is the identity. Thus every doubled direction reduces to one. Distinct mth roots of unity have distinct reductions where p does not divide m: reduce the factorization of X^m−1 and use its separability. Hence each original direction belongs to the p-primary group. The two-anchor coordinate formula descends all sites to Q(ζ_(p^a)); the equal-spoke prime-power argument there gives at most two occurrences of each positive length at each pin. In the other case n≤m+2, as claimed.

For small residue characteristic the invertibility of the signed binomial matrix can fail. For example, m=6 in characteristic five gives the norm power X^6 on F₂₅, and the bijection x↦x^5 preserves these difference powers without being affine over F₂₅. Thus this proof does not cover all arithmetic choices with the same prime-to-p part.
