# Finite support and genuine integral inertia lifts

The support field is the normal closure of the finite point-coordinate field over the original local base field, inside its algebraic closure. Pinned Mathlib provides its finite-dimensionality, normality and characteristic-zero Galois structure. The coefficient automorphism extends through AlgEquiv.liftNormal. Finite order follows from the cardinality of this actual finite Galois group.

The integral coefficient action fixes the original base order, so its unique fraction extension is linear over the base fraction field. The new FiveCoefficientFractionAction module proves this from a fractional numerator and denominator representation.

FiveActualInertiaLift removes the arbitrary integral lift input from the residue-correction chain. Integrality through the coefficient order and normality of the complete support order make it the integral closure over the original base order as well. The actual galRestrict map therefore supplies the integral action of the chosen field automorphism. Injectivity into its fraction field proves agreement with the registered coefficient action. The previously adopted residue correction then yields a field automorphism and its integral action with identity residue action and the same coefficient action.

The sources remain pending native verification. The registered Beal proof remains in progress. Instantiation on the registered normalized order, common-open action compatibility and the global modularity and RM obligations remain to be assembled.

FiveCompleteInertiaLift constructs the concrete integral closure over the complete coefficient DVR, derives its complete local structure and fraction field, and derives contraction of its maximal ideal from the faithful integral local ring homomorphism. FiveRegisteredCompleteMaximal supplies the required intrinsic maximal-ideal completeness and prime-field residue for the registered normalized order.
