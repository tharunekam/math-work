# Odd torsion transport source review

The publication worker reviewed FiveOddTorsionTransport.lean at 72a4bf26bb69d9de7bd393516acd18f8562d52d8.

The corrected nested-power rewrite matches pinned Mathlib's pow_mul orientation. The exponent construction works for every odd natural p, including p equal to one. Raising the transported representative to p+1 preserves both fibre images and gives order dividing p under the two-torsion-kernel hypothesis.

The injectivity, identity and multiplication proofs use subtype extensionality after applying the actual torsionMap. Both reverse map_pow rewrites match the nested generic and closed maps.

The reviewer found no additional static API or tactic issue. Native verification remains pending in source-pinned run 48290208433.
