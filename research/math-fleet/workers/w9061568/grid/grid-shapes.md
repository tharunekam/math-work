# Four-point lines in arbitrarily spaced Cartesian products

Let A₁,…,A_d be nonempty finite subsets of ℝ, each of size at most four. Put P = A₁ × ⋯ × A_d, n = |P| and let r be the number of four-element factors. Let t₄(P) count the affine lines containing exactly four points of P.

Partition the four-element factors into classes C of sets equivalent under invertible real affine maps. Write h_C for the order of the affine symmetry group of a representative. A shape a < b < c < e has h_C = 2 when a + e = b + c and h_C = 1 otherwise. The exact count and its consequence are

    t₄(P) = n ∑_C ((1 + h_C/4)^|C| − 1)/h_C,
    2t₄(P) ≤ n((3/2)^r − 1) ≤ n^(log₄ 6) − n.

The bounds survive generic projection into the real plane. The exponent log₄ 6 is attained by the equally spaced four-letter cubes in the sense of the exact expression above. This statement applies to the full product. A sparse subset can have a different relation between its number of points and the number of four-point lines.

## Classification and count

Every affine line has a nonconstant coordinate that is injective along the line. Therefore a line contains at most four product points. Suppose it contains four and J is its nonempty set of varying coordinates. Each coordinate in J exhausts a four-element alphabet. Any two varying coordinates are related by an invertible affine map on the line, so J lies in one shape class C.

Fix a representative T of that class and choose the least coordinate i₀ of J. Fix an affine bijection T → Aᵢ₀. Its inverse on the i₀-coordinate gives a unique parameter on the four selected points. Each other varying coordinate admits h_C choices for its affine bijection T → Aᵢ. Each coordinate outside J may be set to any of its constant entries. Conversely every such selection gives a four-point line. The unique parametrization at i₀ recovers all the selections, giving exactly h_C^(|J|−1)n/4^|J| lines with support J. Summing over nonempty J in each class proves the formula. An increasing affine symmetry fixes both extremes and so is the identity. The only possible decreasing symmetry sends x to a + e − x, which preserves both interior entries exactly when a + e = b + c.

For the upper bound, sum over all nonempty subsets of the r four-element factors, even those of incompatible shapes. A subset of size j contributes at most 2^(j−1)n/4^j. The binomial sum is n((3/2)^r−1)/2. The second inequality follows from 4^r≤n. The equal-spacing specialization (6^d−4^d)/2 is the classical count of winning lines in multidimensional tic-tac-toe. A geometric-word proof is given in https://www.math.cmu.edu/~wes/pdfs/HalesJ.pdf.

## Planar realization

For a finite P ⊂ ℝ^d, each difference v between two distinct points gives a nonzero linear polynomial (the first component of L(v)) in the coefficients of a variable map L to ℝ². For every noncollinear triple let v,w be its two independent differences. The polynomial det(L(v),L(w)) is nonzero because there exists a linear map sending v,w to the two coordinate unit vectors. The finite product of these nonzero polynomials cannot vanish everywhere over ℝ. Any map on which the product is nonzero is injective on P and preserves collinearity in both directions for triples of distinct points. Incidence on the line spanned by a pair is determined by these triples, hence the complete line spectrum is preserved.

Integer inputs admit an explicit planar map. Index coordinates from zero. If D bounds their pairwise differences in absolute value, choose B = 2D² + 2 and set

    L(x) = (∑ᵢ xᵢBⁱ, ∑ᵢ xᵢ B^(di)).

The first component is injective on the point set, by dominance of the highest nonzero digit in a difference. Each determinant for differences v,w has distinct digit positions j+dk with integer coefficients vⱼwₖ−wⱼvₖ of magnitude at most 2D². If v,w are independent, at least one coefficient is nonzero. Since B−1 exceeds 2D², the term of highest degree dominates the sum of the terms of lower degree. This map therefore preserves the complete line spectrum. Clearing common denominators extends the construction to rational input.

## Verification and scope

FourGrid.lean classifies bounded integer progression coordinates, proves existence and uniqueness of their symbols, and counts canonical side-four grid words. The formal multiplicity theorem proves that every length-d word whose first moving symbol is forward occurs exactly once, and all others occur zero times. The arbitrary-spacing formula and planar realization above are mathematical proofs outside that Lean file. The independent enumeration in test_grid_shapes.py groups pairs by primitive integer direction and intercept, and checks the entire line spectrum before and after projection.

For these products log₄ 6<2 implies the H2 sparsity conclusion for every positive epsilon. A general five-free planar set need not have this product structure. Solymosi and Stojaković's near-quadratic examples exclude a universal power saving; see https://www.erdosproblems.com/101.
