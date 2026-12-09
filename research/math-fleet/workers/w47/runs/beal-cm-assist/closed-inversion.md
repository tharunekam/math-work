# Actual closed-quintic inversion

`FiveClosedInversion.lean` constructs a ring equivalence on the actual fraction field of `CurveRing (0 : k)`. Its coordinate maps are X ↦ −1/X and Y ↦ Y/X³. The source derives injectivity from the actual quadratic evaluation map and reciprocal transcendence, extends through `IsFractionRing.lift`, proves the fourth-power identity by coordinate-ring and fraction-field extensionality, and uses the third iterate as inverse.

The construction requires a field k. Its algebraic inversion identities hold before specializing to characteristic five. Its square fixes X and sends Y to −Y. The eight selected axiom audits and all native compilation are pending.

The current source depends on the owner's exact `FiveDoubleCoverHomExt.lean` at b0a1b3f8a4be30451988638df346998931070e03 and the existing coordinate/embedding modules. The next steps are restriction to the ordinate-inverted open, actual standard wild/tame field equivalences, and their conjugation through this J. The owner continues the registered finite-Galois and reduction-square assembly independently.

`FiveClosedInversionOpen.lean` now constructs the actual ring equivalence on the closed common open. It proves X⁻¹=(X⁴−1)Y⁻² inside the ordinate-inverted ring, checks preservation of coefficients, X, Y and Y⁻¹, and applies the existing finite-order restriction construction. The restricted action has fourth power one and its inclusion in the function field commutes with J. Four additional native audits are pending. The owner's existing common-open localization equivalence identifies this ring with the actual ordinate localization.

`FiveClosedStandardActions.lean` bundles the original wildShift through −1 and tameReflect at zero into actual coordinate-ring equivalences, extends them canonically to the function field, and proves their coordinate actions and orders five and four. The tame parameter remains the exact square root i²=−1. Eight native audits are pending. The open-inversion source also uses a nonreserved coordinate-case binder.

`FiveClosedConjugation.lean` defines actual conjugate ring equivalences J T J⁻¹ and J Q J⁻¹. It derives the reciprocal wild formulas X/(1+X), Y/(1+X)³ and tame formulas −X, −iY, together with orders five and four. The maps use the original standard actions and the constructed fraction-field J. Five additional native audits are pending.

`FiveClosedActionRestrictions.lean` now restricts the actual standard wild and tame actions to the common open, conjugates those restrictions by the actual restricted J, and proves that the resulting open-ring maps commute with the corresponding function-field maps. Their orders are five and four. Six additional native audits are pending. The full assigned J construction, common-open restriction and actual T/Q conjugation now have source proofs across five modules, with 31 selected audits awaiting native checking.

Source review against Lean 4.33.1's actual ext tactic implementation replaced recursive `ext` calls in six ring-equivalence order proofs with explicit `RingEquiv.ext`. This keeps the subsequent subtype and coordinate arguments at their intended equality type. Native checking remains pending.
