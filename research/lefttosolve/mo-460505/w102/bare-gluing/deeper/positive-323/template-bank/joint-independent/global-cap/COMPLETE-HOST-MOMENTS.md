# The complete ternary point-multiplicity system

For a collection of 109 vector three-spaces in F₃⁷, let μ(p) count the chosen hosts containing a projective point p. The condition μ(p) ≡ 1 for every p is equivalent to exactly 903 linearly independent homogeneous equations on the host choices, together with the already fixed total host count modulo three. The 357 four-space disjointness conditions are the degree-six part. Degree eight contributes 357 more, degree ten contributes 161 and degree twelve contributes 28.

## Explicit equations

Take every exponent vector α∈{0,1,2}⁷ of one of those four even degrees. Define Mα(H) by summing p^α over the 13 projective points of H using either sign for each representative. The equation is Σ_H Mα(H)=0 modulo 3. The additional constant coordinate equals 1 modulo 3 for the selected collection.

To prove equivalence, functions F₃⁷→F₃ have a unique polynomial expansion with all exponents at most two. This follows by repeated univariate interpolation at 0,1,2. Even functions under global negation are spanned by the even-total-degree monomials. Restriction to nonzero vectors identifies the even functions there with projective functions. Its one-dimensional kernel is spanned by the indicator of the zero vector, ∏(1−xᵢ²). The coefficient of the degree-fourteen monomial in that indicator is nonzero. Thus the even monomials of degrees 0 through 12 are a basis for all 1,093 projective functions.

The uniform ambient sum for every positive even degree through 12 vanishes modulo three. Indeed, the vector sum of a monomial factors over the seven coordinates. A factor can be nonzero only at a positive even exponent, which in this range of reduced exponents requires all seven exponents to be two. Passing to projective points divides by two, a unit. On a three-space the same summation argument in three coordinate parameters makes the sums of homogeneous terms of degrees two and four vanish. Comparing host incidence against the projective basis now leaves precisely the constant and the 903 indicated degrees. The constant compares the host count with 1 because 13 and 1,093 both have residue 1.

The numbers by degree are coefficients of (1+x+x²)⁷. The degree-six and degree-eight coefficients both equal 357, the degree-ten coefficient equals 161 and the degree-twelve coefficient equals 28.

## Independence and use

The accompanying file gives 904 explicit three-by-seven host bases. On these hosts the 904-by-904 matrix of the constant and the 903 selected moments has determinant 1 modulo three. A second program recomputes all 13 physical points of every basis and performs ordinary ternary Gaussian elimination, including 868 row swaps. This lower bound together with the projective-basis proof above certifies exact rank 904. At a prescribed host count the 903 nonconstant rows remain independent.

The program exposes remainingHostMomentResidue for a list of selected thirteen-point projective hosts. It returns the residue the rest of a completed set must supply. For a complete candidate those residues must all vanish. For an initial selection the individual coordinates can be nonzero and supply constraints for the remaining support choices. The system is an exact restatement of the prior point-degree requirement, not a proof of a full design.

The related point-versus-subspace p-rank is covered by Hamada’s formula and by Peter Sin’s [general intersection-matrix formula](https://people.clas.ufl.edu/sin/files/intersect.pdf). The separate four-space proof includes its geometric disjointness interpretation and a 357-dimensional certificate.
