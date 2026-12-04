# Independent review of the quartic trace-shell obstruction

Reviewed 2026-12-04T21:56:51Z by root, independently of the author agent.

Accepted as an ordinary proof using an exact finite classification; not Lean-verified.

Checked:
- The exact Chebyshev expansion for every radial pair and adjacent-block angle difference.
- Distinct positive trace radii and disjoint cardinalities n=rL for an infinite-order rotation.
- The at-most-two multiplicity of nonmaximal negative frequencies when j!=k; nonconstant coefficient range [-2,1].
- Recovery of j,k,t from each good polynomial label, at most 16 bad partners per fixed j,t, and the threshold r>=66.
- Gauss's lemma: a nonzero integer polynomial vanishing at tau has leading coefficient divisible by the primitive minimal polynomial's leading coefficient. This separates the bounded-coefficient difference polynomials when that coefficient is >=4.
- All conjugates of tau lie in [-2,2]. Integral tau forces integral epsilon and finite order by the bounded-coefficient proof of Kronecker's theorem.
- Complete bounds |B|,|C|<=4A for A=2,3 and the exact quadratic root criterion. The squarefree field condition makes the discriminant d*t² with integral t.
- The displayed three and six nonrational possibilities and their nonsquare norm obstructions.
- The sole rational exception +/-2/3 in Q(zeta_8), with same-parity radial indices and even angle differences reducing to trace -14/9.
- All small-r and L=1 cases, the conservative n/132 constant, and optional radius-one n/264 bound.

The JavaScript blob288811993067733be6ad05ac5b62a5bb7111e068 was rerun independently in V8. Its full structured output exactly matched blobdbb5912c2d2e312c173f9e22c7d04bcaf269c289: 914 coefficient triples and 12 reduced rational fractions for each d=2,3; three and six nonrational candidates; no nonrational passes; rational passes only -2/3 and2/3 for d=2.

Scope: complete adjacent blocks on positive trace radii. This does not classify arbitrary algebraic radii, sparse norm-shell unions, or all planar configurations. The exact root remains unresolved.
