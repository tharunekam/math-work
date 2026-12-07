# Local algebraic conditions for comparing circle distances

Let U be a set of distinct directions on a circle, identified with complex numbers of modulus one. For a nonempty subset S, put Γ(S)=⟨u/v : u,v∈S⟩. Write r(S) for its free abelian rank and t(S) for the transcendence degree of its generated complex field over the algebraic numbers. Always t(S)≤r(S). Call a set of directions independent modulo its multiplicative relations when t(S)=r(S). This condition includes arbitrary finite torsion sets. It permits arbitrarily large rank. It can also hold for every small subset of a configuration with additional global relations.

## One observer and twelve directions

Suppose h sites B lie on a circle of positive radius. A further site p is neither its center nor on that circle. Assume every subset of at most twelve directions of B is independent modulo its multiplicative relations. A spoke is old if its length is also achieved by a pair inside B. Then at most 23 sites carry old spokes. The configuration B∪{p} has at least h−22 distinct rare distances in the canonical convention of unordered multiplicity between 1 and h+1.

Normalize the radius to one. Divide all site directions and p by one fixed site direction, so the normalized direction set U contains 1. An old hit at x∈U has one or two witnesses y∈U/U satisfying

    |p|²−1−conj(p)x−p/x+y+1/y=0.

The witness y is the oriented ratio of endpoints of an old chord of that length. All possible inverse witnesses are included. Each site yields two distinct witnesses except at the diameter y=−1, which meets at most two sites by the two-circle intersection bound.

Take one row (1,x,x⁻¹,y+y⁻¹) for every ordered record (x,y). The actual vector (|p|²−1,−conj(p),−p,1) belongs to its kernel and each coordinate is nonzero. Its rank ρ is at most three. Every minor of size ρ+1 is zero.

Present each u∈U as a root of unity times a Laurent monomial in a free basis of Γ(U). For a minor involving at most four rows, all its x values and both endpoints for each y involve at most twelve sites. Divide the x entries by one of these sites and multiply the x⁻¹ entries by it. On any chosen minor this just multiplies its determinant by a nonzero monomial. The resulting entries use only ratios of sites in this small set. Since its free generators are algebraically independent over the algebraic numbers, a Laurent polynomial in them that evaluates to zero is the zero Laurent polynomial. It stays zero on the character torus of Γ(U). More explicitly, inclusion of the smaller group induces an injective map on their free exponent lattices after quotienting by torsion. Substituting the actual torsion phases and the associated exponent map carries its Laurent identity into the larger Laurent ring. This proves that all original (ρ+1)-minors vanish identically there, with the one global normalization used for every row.

For each of the four coordinate functionals append its row to the matrix. Its new rank at the original assignment is ρ+1, since the functional is nonzero on an actual kernel vector. Preserve a corresponding nonzero minor for each functional. Preserve a nonzero ρ-minor of the original matrix and a coordinate difference distinguishing every originally distinct pair of records. For each pair of records choose just one coordinate where they differ. Every selected nonzero expression is a Laurent polynomial nonzero at the original assignment. Their product remains nonzero on the parameter torus. Some torsion tuple avoids its zero set. To see this, clear Laurent monomials and use that each of the infinitely many roots of unity is eligible in every variable. Induction on the number of variables gives a nonvanishing evaluation. The file below gives the corresponding arbitrary finite polynomial-diagram statement.

After specialization, the rank is exactly ρ and none of the four coordinate functionals vanishes on the whole kernel. A finite union of proper linear subspaces cannot cover a vector space over ℂ. Choose a new kernel vector (C,A,B,L) with all four coordinates nonzero. All the distinct original records are now distinct torsion solutions of

    C+A X+B/X+L(Y+1/Y)=0.

Its Newton polygon has area two and it contains no translate of a one-dimensional subtorus. On a parametrization X=aTᵘ, Y=bTᵛ with both exponents nonzero, the constant C survives without any other term of exponent zero. If exactly one exponent is zero, the two nonconstant powers of the other variable have distinct exponents and nonzero coefficients. Beukers–Smyth therefore bounds the total number M of records by 44. This argument permits the new coefficients to be arbitrary complex numbers. It does not need the specialized coefficient vector to arise from an actual observer.

Let E be the number of old-hit sites, F the number of frequent lengths and D the number of positive lengths on B∪{p}. The count 2E−2≤M gives E≤23. A frequent length must have h old edges and two spokes, because a chord has at most h internal unordered edges and p has at most two spokes of any one length. An antipodal chord has at most h/2 internal edges. Both spokes of each frequent length therefore have distinct inverse witnesses. Giving every old site one record and the two sites of each frequent length a second gives E+2F≤M. The core has at least (h−1)/2 old values, and the remaining h−E sites supply at least (h−E)/2 more values. Consequently 2(D−F)≥2h−1−M≥2h−45, which gives R=D−F≥h−22. The explicit radius-four axial example in the companion note has R=h for every h≥3.

## Two unequal observer radii and ten directions

Now assume the condition only on at most ten directions of B. Choose two off-core observers at distinct positive radii about the center. For each common positive spoke length choose one ordered pair of core sites, one hit for each observer. After the same normalization, the matrix rows are

    (1,x,x⁻¹,y,y⁻¹).

The constant in the actual kernel vector is the difference of the squared observer radii. Its other four coordinates are nonzero because both observers are noncentral. Rank is at most four. Each rank minor requiring an identity uses at most five rows and ten core sites. Simultaneously normalizing their x and y coordinates by any one of those sites multiplies each minor by a nonzero monomial. The preceding specialization argument, this time with five coordinate functionals, keeps all chosen pairs distinct and produces a five-term Laurent equation with five nonzero coefficients. The same Newton polygon and translated-subtorus calculation bound the intersection by 44.

For s selected distinct positive observer radii different from the core radius, choose one observer per radius. Write P_i for its positive spoke values. There are between h/2 and h of these at every observer. If m_d counts the P_i containing d, then Σm_d≥sh/2 and Σm_d²≤sh+44s(s−1). Cauchy–Schwarz gives the total positive-distance bound

    D ≥ s h² / [4(h+44(s−1))].

Thus the number of distances grows at least proportionally to h·min(s,h), with an absolute constant. In any larger n-site set containing these measurements, the global number of rare distances satisfies R>D−n/2 for n≥1, by the total pair budget. All observers may have unrelated angular directions.

## Comparing two complete radius-pair spectra

For any finite collection of sites on positive-radius circles about one center take their set of directions. Suppose every subset of at most twelve directions satisfies the local condition. For two different unordered pairs of positive radii (with repetitions allowed), the two associated full positive length spectra intersect in at most 44 values.

Choose one edge of each type at each matched length. Its ratios X and Y use at most four site directions. The squared-distance equations give a kernel vector for rows

    (1,X+1/X,Y+1/Y).

There are at most three rows in each minor required to vanish, hence at most twelve site directions. The entries already use ratios. Write the actual kernel coefficients as (C,A,B), with A and B nonzero. If C≠0 preserve nonvanishing of all three coordinates as above. If C=0, the sums of the squared radii agree and the products differ, because the unordered pairs of positive radii are different. Thus A+B and A−B are both nonzero. Preserve the four functionals A,B,A+B,A−B on the specialized kernel by appending the corresponding rows and retaining one nonzero minor for each. For the resulting Laurent equation C+A(X+1/X)+B(Y+1/Y)=0 the only additional possibility is that C=0. If a translated subtorus were then contained, its exponents would satisfy |u|=|v|>0, since otherwise the extreme powers could not cancel. Multiplication of the two cancellation equations yields A²=B², which the preserved inequalities exclude. The Newton area bound again gives 44.

For L positive radii with populations h₁≥⋯≥h_L>0, put T=L(L+1)/2. The internal spectrum of an h_i-ring has at least (h_i−1)/2 lengths, and the cross spectrum of rings i<j has at least h_i/2. Each single-type internal value occurs at most h_i times; each single-type cross value occurs at most 2min(h_i,h_j) times, in either case at most the size of the entire configuration. Remove the at most L center-spoke values if the center is present, and all values occurring for multiple types. The total number of removed type memberships is bounded by LT+88 binom(T,2), since an element present in a≥2 types satisfies a≤2 binom(a,2). The remaining memberships represent different globally rare lengths. Therefore

    R ≥ [Σ_i (L−i+1) h_i−L]/2 − LT − 88 binom(T,2).

This gives the previously established weighted leading term with completely explicit errors under a condition on twelve directions. It includes arbitrary angles of arbitrarily large multiplicative rank. For fully generic unrestricted choices, the finite certificates are the selected determinant identities together with maximal-minor inequalities.

## Specializing only the transcendence directions

A second conclusion uses the full angular group, without local independence. Set e=r(U)−t(U). Any finite roster of angular site and ratio records, vanishing minors, nonzero minors, and record-distinguishing inequalities as above admits a specialization into an angular group of free rank at most e. Choose a multiplicative free basis z₁,…,z_r and a maximal algebraically independent subset z₁,…,z_t among it. The field of all basis elements is a finite algebraic extension of K=ℚbar(z₁,…,z_t). Form the finitely generated algebra of all the basis elements, their inverses and the inverses of the finitely many required nonzero inequalities. Every generator is algebraic over K. Inverting one nonzero Laurent polynomial P in z₁,…,z_t makes the finitely generated extension algebra integral over ℚbar[z₁^{±1},…,z_t^{±1},P⁻¹]: clear the denominators of the coefficients of a monic equation for each generator. Choose a torsion tuple with P≠0 and its evaluation maximal ideal in this Laurent base. Lying over supplies a maximal ideal upstairs. Its residue field is algebraic over the algebraically closed field ℚbar, hence equals it. The t chosen directions become roots of unity and the remaining r−t angular basis elements generate the specialized group up to torsion. Previously imposed identities and all specified inequations survive. The new values need only be nonzero complex numbers; all later estimates use split Laurent coordinates. [The Stacks Project, Lemma 10.36.17](https://stacks.math.columbia.edu/tag/00GQ)

For one observer the resulting record equation is C+A X+B/X+L(Y+1/Y)=0 with all coefficients nonzero. In the four-variable group (X,X⁻¹,Y,Y⁻¹) of rank at most 2e, the Evertse–Schlickewei–Schmidt theorem bounds the number of nondegenerate solutions by exp(24^12(2e+1)). A degenerate solution has a cancelling pair among the five summands: any zero proper subsum and its complement both have size at least two. A pair involving C fixes one variable and leaves at most two values for the other (four pairs, at most eight solutions). An inverse pair in one variable fixes at most two choices there and two in the other (two pairs, at most eight). A mixed pair makes Y or Y⁻¹ a fixed multiple of X or X⁻¹. The residual equation is then C plus one monomial with the opposite exponent, giving at most one solution per pair (four pairs, at most four). Thus the number of distinct records is at most exp(24^12(2e+1))+20. The same argument works for the different-observer case with its nonzero constant. In particular the uniform bound depends on the difference between rank and transcendence degree, even when both quantities separately tend to infinity. [Evertse, Schlickewei and Schmidt, Annals of Mathematics 155 (2002), Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)

The 22-times-Newton-area theorem is from Beukers and Smyth, “Cyclotomic points on curves,” §4.1, and applies over complex coefficients. [Paper](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

The accompanying Lean source treats nonvanishing on the torsion torus, the transfer of a finite polynomial diagram at algebraically independent coordinates, and the integer accounting from 44 records to h−22. The geometric matrix argument and the published torsion or finite-rank bound are given here as mathematical proofs.
