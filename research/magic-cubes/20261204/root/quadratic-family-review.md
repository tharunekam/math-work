# Independent review: every quadratic rational change of the (1,4,16) family

Reviewed target: `algebra_after6/all_quadratic_1416.md`, its eighteen-file evidence set, and the earlier full generic group proof. This is an ordinary mathematical and exact-arithmetic review. It is not a Lean kernel receipt and it does not solve the nine-cube root problem.

## Scope accepted

For the moving six-root configuration obtained from the Fermat multiples 1, 4 and 16, no degree-two rational change of the parameter produces a third finite column with nine generically distinct roots. The branch pair, its coefficient height and its constant twist are unrestricted. Individual rational fibers, other moving configurations and higher-degree covers are not excluded.

## Group and degree checks

The three pair covers have squarefree polynomial degrees 42, 762 and 672. The degree pairing on the visible lower and upper columns is respectively `15 I`, `255 I` and `240 I`. The Cartesian coefficient extraction agrees with the previously reviewed differential formula for a cyclic cubic cover. At the stated prime 37, the elliptic unit-root multiplicity is two. The two independent known maps therefore exhaust the rational rank. The finite specialization rows exclude every possible prime in the index bound obtained from the doubled integral degree Gram matrix. A constant equivariant map is one of the three fixed flexes, and only the identity is rational, so there is no omitted rational torsion.

A quadratic pullback of the genus-1348 weighted cover has genus at most 2698: its two parameter branch values have at most six preimages on the cubic cover. The Riemann–Hurwitz bound from the prior function-field audit then gives weighted degree at most 16548. The normalized root ratios have degree at most `(16548 + 1440) / 3 = 5996`. For each direct pair map, the norm triangle inequality bounds the degree of its trace by `4 * 5996` on the pulled-back cover and hence by 11992 on the old cover. The saturated lattices on pairs (1,16) and (4,16) leave exactly 145 and 149 vectors. This restriction does not assume any bound on the chosen quadratic branch polynomial.

The simultaneous residue test uses the same column in both elliptic factors. It includes all affine zeros, all nine infinity points, repeated rational points in the symmetric square, and irreducible degree-two points. Its twelve surviving trace pairs are not mistaken for an exhaustive column list; they define twelve further intersections.

## Intersection and specialization checks

The curve is the fiber product of two degree-three maps to the common projective upper-root coordinate. In the product of the two elliptic curves its divisor class is the external product class `(3,3)`, so a proper intersection with a translated inverse has degree 18. Extra geometric endomorphisms of the elliptic factors do not change this divisor-class computation.

The 63 old points over `Q(omega)(u)` are exact sections. The formula for a phase rotation is determined by its action on the invariant differential and on the origin. Independence over the Eisenstein integers follows from independence over the integers by subtracting the conjugate relation, and does not require an extra rank assumption over the quadratic constant field. The symbolic orbit enumeration therefore proves generic inclusion of all counted old partners.

At a finite common point the Gauss slope is `h^2/j^2`. Its derivative along the first invariant coordinate is `2 A k^2 h/j^5`, up to a nonzero common normalization. At a partner under `T-P`, the sign of the second derivative reverses. Equal generic slopes and a nonzero sum of the displayed curvatures give intersection multiplicity exactly two. Unequal slopes give multiplicity one. The zero trace is separately excluded for finite points by the Fermat inversion formula.

The important specialization step is **not** just a finite search. After the injective substitution `u = u0 + 43 t`, the Gauss discrete valuation has residue field `F43(t)` and the special intersection is the tested constant scheme. Subtracting the proved old horizontal sections with their generic multiplicities leaves an effective proper residual Cartier divisor. Finite local contact at one point ensures the two geometrically irreducible special curves are distinct, so their whole intersection is finite. At every point of residue degree at most two, the exact special multiplicity is already occupied by an old section. The residual therefore has no point over `F43^2`, including no point hidden at an old tangency. A generic point of degree at most two would specialize to a point over an extension of `F43(t)` of degree at most two; a finite constant scheme can have such a point only when it has a point over `F43^2`. This gives the required contradiction.

## Independent arithmetic

`root/quadratic_intersection_audit.py` imports none of the author's finite-field or curve routines. It constructs the original six entries by exact `Fraction` doubling, then enumerates the full quadratic field using scalar arithmetic with nonsquare 2. At each of the three selected residues it finds 1494 points on the column curve, and checks the embedding is injective. For all twelve traces it independently reproduces the old-point counts. The eleven nonzero traces have respectively 6 or 0 transverse points and 6, 3 or 0 ordinary double contacts exactly as in the report; every computed tangent curvature sum is nonzero. The zero trace has only the nine boundary points. The complete output is `quadratic_intersection_audit.json`.

The smaller anti-Cartier branch-height calculation was separately audited by another agent, including all 2654 stored residue orbits and all 1732817 primitive branch polynomials through height 80. It is superseded in scope by the uniform theorem but remains a useful independent route. No finite branch-height test is used as a substitute for the residual-divisor argument.

Conclusion: the stated quadratic-family theorem is supported by a complete argument and independent exact computation. Full root solved: **false**. Official checker accepted: **false**.
