# Euclidean sharpness examples for the registered eight-pin case

These 15 explicit sets of sixteen points have integer coordinates and no collinear triples. Each satisfies every hypothesis of the H3 problem. For a row with labels `span` and `mode`, every joined witness has that exact difference of endpoint ranks and those exact chain sizes. The two decimal digits of `mode` give the false and true lengths respectively.

Run `node verify-planar-profiles.mjs planar-profiles.json`. The independent verifier uses signed integer determinants, tests every four-point packet, enumerates all triples in every five- and six-set for the monochromatic hypotheses, and enumerates both types of joined witnesses. Current witnesses are below.

| Endpoint span | Chain lengths (false, true) | All endpoint pairs |
| --- | --- | --- |
| 5 | (4, 4) | (10, 15) |
| 5 | (5, 3) | (0, 5) |
| 6 | (4, 4) | (7, 13) |
| 6 | (5, 3) | (7, 13) |
| 7 | (4, 4) | (3, 10) |
| 7 | (5, 3) | (0, 7) |
| 8 | (4, 4) | (3, 11) |
| 8 | (5, 3) | (7, 15) |
| 9 | (4, 4) | (5, 14) |
| 9 | (5, 3) | (1, 10) |
| 10 | (4, 4) | (5, 15) |
| 10 | (5, 3) | (5, 15) |
| 11 | (4, 4) | (2, 13) |
| 11 | (5, 3) | (1, 12) |
| 12 | (5, 3) | (0, 12) |

The separate [abstract classification](SHARP-SPANS.md) covers all fifteen span/type alternatives for packet colorings.

Lean verifies the integer determinants, the eight signs, and the endpoint exclusions in [PlanarSharpness.lean](PlanarSharpness.lean). [CanonicalPlanarSharpness.lean](CanonicalPlanarSharpness.lean) gives the same fifteen necessary choices for the finite-set predicates in the registered H3 statement, restricted to integer plane configurations. Both checks used Lean 4.36.0. The universal submission has its own pinned Lean 4.33.1 checker.

[Coordinate verification receipt](planar-sharpness-receipt.json) · [Canonical verification receipt](canonical-planar-sharpness-receipt.json) · [Independent exhaustive subset counts](verify-planar-fifteen.json)
