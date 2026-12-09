# Fixed-infinity affine coefficient review

The reviewed source is FiveFixedInfinityAffineCoefficients.lean at b8a93387cedfe0d710b6ff4bd729b3cda0c393b4. Its SHA-256 is f2f001b19edb65a6720385ae0a7882eca68bc88a7100c2817ad1e8211215f0ff.

The relation At = qA + lambdat*l*d and q*lambda = lambdat*l give At = q(A + lambda*d). The transformed denominator therefore equals q(A + lambda*t). Substituting this identity in the proposed affine abscissa expression leaves numerator qA(t-d), with exactly the claimed translation and multiplier. The ordinate expression follows by the cube of the same denominator identity. The supplied nonzero assumptions cover every denominator used in cancellation.

The integral coefficient definitions use products, powers, inverse units, and the ring-equivalence images of units. Their multipliers are units in the coefficient ring. The stated reduction formulas follow from inertia and the residues A=D=q=1. The coefficient source keeps these obligations explicit.

The same source pin's FiveAffineCurveRestriction still writes subtype multiplication and addition preservation as map_mul Phi z w and map_add Phi z w. Earlier native CommonOpenUnits diagnostics required explicit base-field coercions in this pattern. The coefficient owner was informed and retains source ownership. No source was edited during this review.

The five new coefficient declarations await their native checker result.
