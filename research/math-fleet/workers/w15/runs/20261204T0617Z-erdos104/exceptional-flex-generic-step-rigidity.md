# Flex exceptional cubics: generic fixed-metric rigidity and a smaller threshold

Ordinary mathematics, independent review pending. This extends the local smooth-cubic group-law grid result, not the unrestricted Erdős 104 theorem. No full-target Lean proof is claimed.

## Flex normal form

Use the coordinates and exceptional isotropic-divisor hypothesis of large-smooth-cubic-grid-rigidity.md. As in exceptional-cubic-generic-step-rigidity.md, rotate and scale the defining cubic so its linear coefficient of h^2 is x; translate center coordinates to remove the x^2 and xy terms of the quadratic coefficient of h. The remaining coefficient is s y^2. The metric point O=[0:0:1] is a flex precisely when s=0, since the line x=0 then intersects triply at O and irreducibility forbids x as a component. In this case the discriminant of the residual quadratic on a pencil line through O is divisible by x^2+y^2, since each isotropic line is tangent at its other intersection. Equivalently the cubic has form

    x h^2 = (x^2+y^2)(a x+b y).

Here b is nonzero by irreducibility. Reflection y -> -y if necessary makes b positive, then h -> h/sqrt(b) gives b=1 and replaces a by a/b. These are metric similarities of the primal center plane, preserving the nonvanishing condition. For each real a the normalized cubic is smooth: in the chart x=1 it is

    Y^2 = (X^2+1)(X+a),   X=y/x, Y=h/x,

with three distinct roots; O is the unique point at infinity and is smooth. Over C exclude a=±i. In this normal form every admissible support label has x nonzero, since x=0 on the cubic forces y=0 (O, which has zero normal). Thus x is a globally suitable homogeneous chart form for the actual finite grid. The group origin is O. With U=X+a the norm square q=1+X^2 satisfies q=Y^2/U. The exceptional square class is that of U, the nontrivial unramified 2-torsion class, consistent with the general exceptional-character argument.

## Exact sample

Take a=1, so Y^2=U^3-2U^2+2U. The rational point P=(2,2) has infinite order: the good reductions at 5 and 7 have exact orders 4 and 3 respectively, as checked by the companion script. For rational torsion, its prime-to-5 part injects into reduction at 5. Order 3 of the reduction at 7 would imply a nonzero 3-primary component, contradicting order 4 at 5.

Use the group-law step R=P, A=5P, B=20P. The fifteen labels have multiples 5..9, 20..24, and -(27..31). (Using the previous nonflex sample A=P would give parallel opposite labels in this flex chart; that sampling map was rejected here.) The raw line coordinates are (1,U-1,Y), and q=1+(U-1)^2.

The companion exact script check-flex-exceptional-sample.py checks prime p=100103, good reduction, all 105 normal determinants, all 19 concurrency conditions, 19 distinct centers, the rank-18 concurrency matrix and nonzero omitted-cell kernel weight. RREF shows columns 0..17 independent. It computes the fifteen unscaled metric moment coefficients times square roots of q, checks each square root, and tests all 32 signed sums in each of the three families. All 96 are nonzero modulo p. The complete stdout and local source SHA-256 are recorded in receipts/flex-exceptional-sample.stdout.txt and below. Only rational group-law calculations with nonzero denominators at the good reduction are used; the chord-and-tangent arithmetic and verified modular nondegeneracies lift to characteristic zero.

The polynomial cofactor normalization and denominator clearing from large-smooth-cubic-grid-rigidity.md multiply the unscaled stress moments by one common nonzero scalar at this sample: the matrix row multiplier is D_e and its left-kernel weights rescale accordingly. For each five-label family, take the product over the sixteen sign words with first sign +1 of its five-term stress sum. Flipping any one radical permutes factors, with sixteen sign negations when the first sign is flipped. Consequently the product is polynomial in the raw line coordinates after replacing radical squares by q. Its degree is at most 16*133=2128. At the sample its reduction is nonzero, hence its rational characteristic-zero value is nonzero. In particular every signed A-family sum is a nonzero meromorphic function for this cubic and step. This establishes nonvanishing of the family product, not just the existence of a finite-field configuration.

## Finite exceptional steps and generic flex parameters

Fix a=1 and vary R on E. Evaluate the A-family product on A=5R, B=20R and D_k=-(25+k)R (k=2..6). This is a rational function b_A(R), nonzero at P. The sum of n^2 over n=5..9,20..24,27..31 is 6900. Each chart divisor x=0 on E has degree 3, and multiplication by n has degree n^2. The sum of the fifteen pulled-back chart divisors therefore has degree 20700 and bounds all raw coordinate poles. The degree-2128 product has poles of total degree at most 44,049,600. Excluding its zeros and all chart zeros yields at most 44,070,300 distinct complex exceptional steps. For every other R the A-family product is not identically zero as a function on E x E; if an actual nondegenerate grid exists, it is also nonzero on the generic nondegenerate open set.

The smooth family over the complex affine a-line minus ±i is irreducible, with smooth projection and geometrically integral fibers. The same sample evaluation map gives a rational function on the total family of steps; it is not identically zero by the sample. Its nonzero regular locus projects to a nonempty Zariski-open subset of the parameter line (smooth maps are open). Thus all but finitely many real normalized flex parameters have this property with only finitely many exceptional complex steps per parameter; the above uniform numerical step bound applies in every such fiber. This is not a classification of the remaining finite parameter or step loci.

## Return to the smaller threshold in both exceptional families

The isogeny-character decomposition of exceptional-cubic-character-recurrence.md implies that every full signed stress is nonzero meromorphically on E' x E' if every signed A-family stress is nonzero. This holds for the flex pairs just proved and also the qualifying nonflex pairs in exceptional-cubic-generic-step-rigidity.md. Crucially, the full sign product in Section 2 of large-smooth-cubic-grid-rigidity.md is a polynomial in raw line coordinates regardless of independence of the radicals: the formal sign-product invariance under flipping each radical is purely algebraic. Its degree bound is 133*2^14 = 2,179,072. Once all full signed factors are nonzero on the common connected cover, their product is nonzero there and the resulting rational polynomial on E x E is nonzero too (pullback by the surjective isogeny is injective). No independent-square-class assumption is necessary for this step.

Use the original fiber argument downstairs, where ten varying label maps have total chart pole bound 30, not the degree-60 upstairs bound. On a nonzero sampled fiber the sign product has at most d=65,372,160 zeros; at most d sampled fibers can vanish identically, by the same auxiliary-fiber argument. For m-4>d a translated 19-cell core has nonzero stress for every sign. The whole-grid parallel-redrawing homothety and local coincidence argument from large-smooth-cubic-grid-rigidity.md therefore applies with m>=65,372,165 for both qualifying exceptional families. This improves the previous sufficient threshold 130,744,325 and does not depend on generic metric perturbations.

The result is fixed-metric LOCAL rigidity for the specified nondegenerate full group-law grids. It does not force such a grid in arbitrary rich-circle data, bound its neighborhood scale uniformly, exclude all residual exceptional pairs, or solve the original theorem. The ordinary proof is pending independent review and formalization. The helper Lean baseline remains 104 theorems in 21 verified files; no new Lean declaration is claimed.

Certificate: local Python exit 0; exact source SHA-256 396ef5e4dd0e804b0f334af012a630f8471994e522f8098eafc2795da7d26ed1.
