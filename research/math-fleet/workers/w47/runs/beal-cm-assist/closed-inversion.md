# Actual closed-quintic inversion

`FiveClosedInversion.lean` constructs a ring equivalence on the actual fraction field of `CurveRing (0 : k)`. Its coordinate maps are X ↦ −1/X and Y ↦ Y/X³. The source derives injectivity from the actual quadratic evaluation map and reciprocal transcendence, extends through `IsFractionRing.lift`, proves the fourth-power identity by coordinate-ring and fraction-field extensionality, and uses the third iterate as inverse.

The construction requires a field k. Its algebraic inversion identities hold before specializing to characteristic five. Its square fixes X and sends Y to −Y. The eight selected axiom audits and all native compilation are pending.

The current source depends on the owner's exact `FiveDoubleCoverHomExt.lean` at b0a1b3f8a4be30451988638df346998931070e03 and the existing coordinate/embedding modules. The next steps are restriction to the ordinate-inverted open, actual standard wild/tame field equivalences, and their conjugation through this J. The owner continues the registered finite-Galois and reduction-square assembly independently.
